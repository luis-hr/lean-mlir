/-
Part 1 of the matmul proof: the three nested loops, written as an ordinary Lean
function over the heap (`matmulLoops`), compute `matmulSpec` — for ALL sizes
`m`, `n`, `p`, by induction (one loop invariant per loop). Nothing here mentions
the constants 200, 300, 400, so no proof ever unrolls a loop.

Part 2 (`MatmulTheorem.lean`) connects the parsed MLIR program to
`matmulLoops 200 400 300`.

Structure:
* `forLoop_run`: the loop rule — if each iteration takes heap `spec k` to
  `spec (k+1)`, the loop takes `spec 0` to `spec n`.
* `load_2d`, `write_2d`: what `loadMemory`/`writeMemory` do on a 2-D buffer.
* `innerLoop_run`, `midLoop_run`, `matmulLoops_run'`: one invariant per loop.
  The heap is always `withC h₀ c D`: the initial heap with only `C`'s contents
  changed, which is the frame property.
* `matmulLoops_run`: the result, stated with `matmulSpec`.
-/
import SSA.Projects.MLIRSem.Memref.Semantics
import SSA.Projects.MLIRSem.Scf.Semantics
import SSA.Projects.MLIRSem.VectorD.Semantics

open Builtin Scf

namespace MatmulLoops

/-- A loop rule for `forLoop` over the heap: if each iteration takes the heap
    `spec k` to `spec (k+1)`, the loop takes `spec 0` to `spec n`. -/
theorem forLoop_run (n : Nat) (body : Nat → Unit → MemM Unit) (spec : Nat → Heap)
    (hstep : ∀ k < n, (body k ()).run (spec k) = .ok ((), spec (k + 1))) :
    (forLoop n id body ()).run (spec 0) = .ok ((), spec n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ih' := ih (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    unfold forLoop at ih' ⊢
    rw [List.range_succ, List.foldlM_append]
    simp only [StateT.run_bind, List.foldlM_cons, List.foldlM_nil, bind_pure]
    rw [ih']
    simp only [id]
    exact hstep n (Nat.lt_succ_self n)


abbrev i32 : Scalar := .int (.int 32)

/-- Reading element `[i, k]` of a 2-D `i32` buffer. -/
theorem load_2d (h : Heap) (l : Nat) (D : Fin r → Fin q → IntW 32)
    (hl : h l = some ⟨i32, [r, q], D⟩) (i k : Nat) (hi : i < r) (hk : k < q) :
    (loadMemory i32 l [i, k]).run h = .ok (D ⟨i, hi⟩ ⟨k, hk⟩, h) := by
  simp [loadMemory, hl, readVec, hi, hk]
  rfl

/-- `D` with element `[i, j]` replaced by `v`. -/
def update2 (D : Fin r → Fin q → α) (i j : Nat) (v : α) : Fin r → Fin q → α :=
  fun x y => if x.val = i ∧ y.val = j then v else D x y

/-- Writing element `[i, j]` of a 2-D `i32` buffer. -/
theorem write_2d (h : Heap) (l : Nat) (D : Fin r → Fin q → IntW 32)
    (hl : h l = some ⟨i32, [r, q], D⟩) (i j : Nat) (hi : i < r) (hj : j < q) (v : IntW 32) :
    (writeMemory i32 l v [i, j]).run h =
      .ok ((), fun l' => if l' = l then some ⟨i32, [r, q], update2 D i j v⟩ else h l') := by
  simp [writeMemory, hl, writeVec, hi, hj]
  show Except.ok _ = Except.ok _
  congr 2
  funext l'
  split
  · congr 2
    funext x y
    simp only [update2]
    by_cases hx : x.val = i
    · obtain rfl : x = ⟨i, hi⟩ := Fin.ext hx
      by_cases hy : y.val = j <;> simp [hy]
    · simp [hx]
  · rfl


/-! ## The loops -/

/-- One iteration of the innermost loop: `C[i][j] := C[i][j] + A[i][k] * B[k][j]`. -/
def innerBody (a b c i j : Nat) (k : Nat) (_ : Unit) : MemM Unit := do
  let x ← loadMemory i32 a [i, k]
  let y ← loadMemory i32 b [k, j]
  let s ← loadMemory i32 c [i, j]
  writeMemory i32 c (addPoison s (mulPoison x y)) [i, j]

def innerLoop (n a b c i j : Nat) : MemM Unit := forLoop n id (innerBody a b c i j) ()
def midLoop (p n a b c i : Nat) : MemM Unit := forLoop p id (fun j _ => innerLoop n a b c i j) ()
def matmulLoops (m n p a b c : Nat) : MemM Unit := forLoop m id (fun i _ => midLoop p n a b c i) ()

/-! ## Specifications -/

/-- The heap `h₀`, with the buffer at `c` holding `D`. -/
def withC (h₀ : Heap) (c : Nat) (D : Fin m → Fin p → IntW 32) : Heap :=
  fun l => if l = c then some ⟨i32, [m, p], D⟩ else h₀ l

/-- The first `k` steps of the dot product of row `i` of `A` and column `j` of `B`,
    starting from `s`. -/
def dotUpTo (A : Fin m → Fin n → IntW w) (B : Fin n → Fin p → IntW w) (i : Fin m) (j : Fin p)
    (s : IntW w) : Nat → IntW w
  | 0     => s
  | k + 1 =>
    if h : k < n then addPoison (dotUpTo A B i j s k) (mulPoison (A i ⟨k, h⟩) (B ⟨k, h⟩ j))
    else dotUpTo A B i j s k

/-! ## Heap bookkeeping -/

theorem withC_ne (h₀ : Heap) (D : Fin m → Fin p → IntW 32) (hl : l ≠ c) :
    withC h₀ c D l = h₀ l := by simp [withC, hl]

theorem withC_self (h₀ : Heap) (D : Fin m → Fin p → IntW 32) :
    withC h₀ c D c = some ⟨i32, [m, p], D⟩ := by simp [withC]

theorem withC_withC (h₀ : Heap) (D E : Fin m → Fin p → IntW 32) :
    (fun l' => if l' = c then some (⟨i32, [m, p], E⟩ : Buffer) else withC h₀ c D l') = withC h₀ c E := by
  funext l'; by_cases h : l' = c <;> simp [withC, h]

theorem withC_eq (h₀ : Heap) (C : Fin m → Fin p → IntW 32) (hC : h₀ c = some ⟨i32, [m, p], C⟩) :
    withC h₀ c C = h₀ := by
  funext l'; by_cases h : l' = c <;> simp [withC, h, hC]

theorem update2_same (D : Fin r → Fin q → α) (hi : i < r) (hj : j < q) :
    update2 D i j (D ⟨i, hi⟩ ⟨j, hj⟩) = D := by
  funext x y; unfold update2; split
  · next h =>
    obtain ⟨h1, h2⟩ := h
    obtain rfl : x = ⟨i, hi⟩ := Fin.ext h1
    obtain rfl : y = ⟨j, hj⟩ := Fin.ext h2
    rfl
  · rfl

theorem update2_get (D : Fin r → Fin q → α) (v : α) (hi : i < r) (hj : j < q) :
    update2 D i j v ⟨i, hi⟩ ⟨j, hj⟩ = v := by
  simp [update2]

theorem update2_update2 (D : Fin r → Fin q → α) (v v' : α) :
    update2 (update2 D i j v) i j v' = update2 D i j v' := by
  funext x y; unfold update2; split <;> rfl

/-! ## The innermost loop -/

-- (`simp only [bind, Except.bind]` reduces `Except.ok x >>= f` to `f x`; the
-- linter wrongly reports these arguments as unused)
set_option linter.unusedSimpArgs false in
theorem innerLoop_run (h₀ : Heap) (a b c : Nat) (hac : a ≠ c) (hbc : b ≠ c)
    (A : Fin m → Fin n → IntW 32) (B : Fin n → Fin p → IntW 32)
    (hA : h₀ a = some ⟨i32, [m, n], A⟩) (hB : h₀ b = some ⟨i32, [n, p], B⟩)
    (D : Fin m → Fin p → IntW 32) (i j : Nat) (hi : i < m) (hj : j < p) :
    (innerLoop n a b c i j).run (withC h₀ c D) =
      .ok ((), withC h₀ c (update2 D i j (dotUpTo A B ⟨i, hi⟩ ⟨j, hj⟩ (D ⟨i, hi⟩ ⟨j, hj⟩) n))) := by
  let spec : Nat → Heap := fun k =>
    withC h₀ c (update2 D i j (dotUpTo A B ⟨i, hi⟩ ⟨j, hj⟩ (D ⟨i, hi⟩ ⟨j, hj⟩) k))
  have h0 : withC h₀ c D = spec 0 := by simp only [spec, dotUpTo, update2_same]
  rw [h0]
  apply forLoop_run n _ spec
  intro k hk
  simp only [spec, innerBody, StateT.run_bind]
  rw [load_2d _ a A (by rw [withC_ne _ _ hac]; exact hA) i k hi hk]
  simp only [bind, Except.bind]
  rw [load_2d _ b B (by rw [withC_ne _ _ hbc]; exact hB) k j hk hj]
  simp only [bind, Except.bind]
  rw [load_2d _ c _ (withC_self _ _) i j hi hj]
  simp only [bind, Except.bind]
  rw [write_2d _ c _ (withC_self _ _) i j hi hj, withC_withC, update2_update2, update2_get]
  simp [dotUpTo, hk]


/-! ## The middle loop -/

/-- The columns of row `i` below `j'` are done. -/
def midSpec (A : Fin m → Fin n → IntW 32) (B : Fin n → Fin p → IntW 32)
    (D : Fin m → Fin p → IntW 32) (i j' : Nat) : Fin m → Fin p → IntW 32 :=
  fun x y => if x.val = i ∧ y.val < j' then dotUpTo A B x y (D x y) n else D x y

theorem midLoop_run (h₀ : Heap) (a b c : Nat) (hac : a ≠ c) (hbc : b ≠ c)
    (A : Fin m → Fin n → IntW 32) (B : Fin n → Fin p → IntW 32)
    (hA : h₀ a = some ⟨i32, [m, n], A⟩) (hB : h₀ b = some ⟨i32, [n, p], B⟩)
    (D : Fin m → Fin p → IntW 32) (i : Nat) (hi : i < m) :
    (midLoop p n a b c i).run (withC h₀ c D) = .ok ((), withC h₀ c (midSpec A B D i p)) := by
  have h0 : withC h₀ c D = (fun j' => withC h₀ c (midSpec A B D i j')) 0 := by
    show _ = withC h₀ c _
    congr 1; funext x y; simp [midSpec]
  rw [h0]
  apply forLoop_run p _ (fun j' => withC h₀ c (midSpec A B D i j'))
  intro j hj
  try simp only
  rw [innerLoop_run h₀ a b c hac hbc A B hA hB _ i j hi hj]
  congr 3
  funext x y
  simp only [update2, midSpec]
  by_cases hx : x.val = i
  · obtain rfl : x = ⟨i, hi⟩ := Fin.ext hx
    by_cases hy : y.val = j
    · obtain rfl : y = ⟨j, hj⟩ := Fin.ext hy
      simp
    · have : y.val < j + 1 ↔ y.val < j := by omega
      simp [hy, this]
  · simp [hx]

/-! ## The outer loop -/

/-- The rows below `i'` are done. -/
def outerSpec (A : Fin m → Fin n → IntW 32) (B : Fin n → Fin p → IntW 32)
    (C : Fin m → Fin p → IntW 32) (i' : Nat) : Fin m → Fin p → IntW 32 :=
  fun x y => if x.val < i' then dotUpTo A B x y (C x y) n else C x y

theorem matmulLoops_run' (h₀ : Heap) (a b c : Nat) (hac : a ≠ c) (hbc : b ≠ c)
    (A : Fin m → Fin n → IntW 32) (B : Fin n → Fin p → IntW 32)
    (hA : h₀ a = some ⟨i32, [m, n], A⟩) (hB : h₀ b = some ⟨i32, [n, p], B⟩)
    (C : Fin m → Fin p → IntW 32) :
    (matmulLoops m n p a b c).run (withC h₀ c C) = .ok ((), withC h₀ c (outerSpec A B C m)) := by
  have h0 : withC h₀ c C = (fun i' => withC h₀ c (outerSpec A B C i')) 0 := by
    show _ = withC h₀ c _
    congr 1
  rw [h0]
  apply forLoop_run m _ (fun i' => withC h₀ c (outerSpec A B C i'))
  intro i hi
  try simp only
  rw [midLoop_run h₀ a b c hac hbc A B hA hB _ i hi]
  congr 3
  funext x y
  simp only [midSpec, outerSpec]
  by_cases hx : x.val = i
  · have : x.val < i + 1 := by omega
    simp [hx, y.isLt]
  · have : x.val < i + 1 ↔ x.val < i := by omega
    simp [hx, this]

/-! ## Connecting to the functional model -/

/-- Functional model: `C₀ + A · B`, accumulating over `k` in the program's order. -/
def matmulSpec (C : Fin m → Fin p → IntW w) (A : Fin m → Fin n → IntW w)
    (B : Fin n → Fin p → IntW w) : Fin m → Fin p → IntW w :=
  fun i j => Fin.foldl n (fun s k => addPoison s (mulPoison (A i k) (B k j))) (C i j)

/-- `dotUpTo` after `k ≤ n` steps is the fold over the first `k` indices. -/
theorem dotUpTo_eq_foldl (A : Fin m → Fin n → IntW w) (B : Fin n → Fin p → IntW w)
    (i : Fin m) (j : Fin p) (s : IntW w) :
    ∀ k (hk : k ≤ n), dotUpTo A B i j s k =
      Fin.foldl k (fun s (t : Fin k) => addPoison s (mulPoison (A i (t.castLE hk)) (B (t.castLE hk) j))) s
  | 0, _ => by simp [dotUpTo]
  | k + 1, hk => by
    rw [Fin.foldl_succ_last, dotUpTo, dif_pos (by omega), dotUpTo_eq_foldl A B i j s k (by omega)]
    rfl

theorem outerSpec_eq (A : Fin m → Fin n → IntW 32) (B : Fin n → Fin p → IntW 32)
    (C : Fin m → Fin p → IntW 32) : outerSpec A B C m = matmulSpec C A B := by
  funext x y
  simp only [outerSpec, x.isLt, if_true, matmulSpec]
  rw [dotUpTo_eq_foldl A B x y _ n (Nat.le_refl n)]
  rfl

/-- **The three loops compute `matmulSpec`, for any sizes.** From a heap where
    `a` and `b` hold `A` and `B`, and `c` (different from both) holds `C`, the
    loops succeed and leave `matmulSpec C A B` at `c`, every other location
    unchanged. -/
theorem matmulLoops_run (h₀ : Heap) (a b c : Nat) (hac : a ≠ c) (hbc : b ≠ c)
    (A : Fin m → Fin n → IntW 32) (B : Fin n → Fin p → IntW 32) (C : Fin m → Fin p → IntW 32)
    (hA : h₀ a = some ⟨i32, [m, n], A⟩) (hB : h₀ b = some ⟨i32, [n, p], B⟩)
    (hC : h₀ c = some ⟨i32, [m, p], C⟩) :
    (matmulLoops m n p a b c).run h₀ =
      .ok ((), fun l => if l = c then some ⟨i32, [m, p], matmulSpec C A B⟩ else h₀ l) := by
  conv => lhs; rw [← withC_eq h₀ C hC]
  rw [matmulLoops_run' h₀ a b c hac hbc A B hA hB C, outerSpec_eq]
  rfl

#print axioms matmulLoops_run

end MatmulLoops
