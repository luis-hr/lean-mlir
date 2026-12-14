/-
The matmul program (`Combined/Matmul.lean`) implements its functional model.

The proof has two parts:
1. `MatmulLoops.matmulLoops_run` (in `MatmulLoops.lean`): three nested `forLoop`s
   of plain Lean loads and stores compute `C + A · B`, by induction on the bounds.
2. `matmul_denote` (here): the denotation of the parsed program *is* those loops.
   This unfolds the program once; the loops themselves are never unrolled.
-/
import SSA.Projects.MLIRSem.Combined.Matmul
import SSA.Projects.MLIRSem.Combined.MatmulLoops

namespace MLIRSem
open Builtin LeanMLIR
open MatmulLoops (matmulSpec matmulLoops midLoop innerLoop innerBody i32)

/-- The arguments `^entry(%A, %B, %C)`: references to locations `a`, `b`, `c`
    (in reverse: the last block argument is variable 0). -/
def matmulArgs (a b c : Nat) :
    Ctxt.Valuation (Ctxt.ofList [Ty.memref [none, some 300] i32,
      Ty.memref [none, some 300] i32, Ty.memref [none, some 400] i32]) :=
  Ctxt.Valuation.ofHVector [c, b, a]ₕ

/-! ## Lemmas used by part 2 -/

-- (some simp arguments are only needed for one of the two `representable` checks)
set_option linter.unusedSimpArgs false in
/-- A signed `scf.for %iv = 0 to n step 1` over `index` (for a small enough `n`)
is a plain loop of `n` iterations, with `iv = k` at iteration `k`. -/
theorem scfFor_const {σ} (n : Int) (h0 : 0 ≤ n) (hn : n < 2^63)
    (body : IntW IntType.index.width → σ → MemM σ) (init : σ) :
    Scf.scfFor (m := MemM) false IntType.index.width (.value (BitVec.ofInt _ 0))
      (.value (BitVec.ofInt _ n)) (.value (BitVec.ofInt _ 1)) body init
    = Scf.forLoop n.toNat id (fun k s => body (.value (BitVec.ofNat 64 k)) s) init := by
  have hn' : (BitVec.ofInt 64 n).toInt = n := by
    rw [BitVec.toInt_ofInt]
    apply Int.bmod_eq_of_le <;> omega
  have h1 : (BitVec.ofInt 64 1).toInt = 1 := by decide
  have h0' : (BitVec.ofInt 64 0).toInt = 0 := by decide
  have ht : ((n - 0 + 1 - 1) / 1).toNat = n.toNat := by simp
  -- the final value of `iv` is in range, both as a signed and as an unsigned number
  have hs : -2 ^ (64 - 1) ≤ 0 + (↑n.toNat : Int) * 1 ∧ 0 + (↑n.toNat : Int) * 1 < 2 ^ (64 - 1) := by
    constructor <;> omega
  have hu : 0 ≤ 0 + (↑n.toNat : Int) * 1 ∧ 0 + (↑n.toNat : Int) * 1 < 2 ^ 64 := by
    constructor <;> omega
  simp only [Scf.scfFor, Scf.scfForInt, Scf.tripCount, Scf.representable, IntType.width, index_def,
    Bool.false_eq_true, if_false, if_true, Bool.not_false, Bool.not_true, hn', h1, h0', ht, hs, hu,
    show ¬ ((1 : Int) ≤ 0) by decide, Scf.forLoop, id]
  simp only [and_self, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
  simp

/-- A loop whose state is the empty `HVector` (no `iter_args`) is a loop over `Unit`. -/
theorem forLoop_unit [Monad m] [LawfulMonad m] {A : α → Type} (n : Nat)
    (f : Nat → HVector A [] → m (HVector A [])) (g : Nat → Unit → m Unit)
    (h : ∀ k < n, f k .nil = (fun _ => .nil) <$> g k ()) :
    Scf.forLoop n id f .nil = (fun _ => .nil) <$> Scf.forLoop n id g () := by
  unfold Scf.forLoop
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append, List.foldlM_append,
      ih (fun k hk => h k (by omega))]
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, id, map_bind, bind_map_left]
    congr 1; funext s
    cases s
    exact h n (by omega)

theorem addiPoison_noflags (x y : IntW w) : Arith.addiPoison {} x y = addPoison x y := by
  unfold IntW at x y
  cases x <;> cases y <;> rfl

theorem muliPoison_noflags' (x y : IntW w) : Arith.muliPoison {} x y = mulPoison x y := by
  unfold IntW at x y
  cases x <;> cases y <;> rfl

theorem HVector.nil_append' {A : α → Type} {bs : List α} (x : HVector A []) (ys : HVector A bs) :
    x.append ys = ys := by cases x; rfl

theorem toIndices_two (s₁ s₂ : Option Nat) (i j : BitVec 64) :
    Memref.toIndices [s₁, s₂] (PoisonOr.value i ::ₕ PoisonOr.value j ::ₕ .nil) =
      some [i.toNat, j.toNat] := rfl

/-! ## Part 2: the program denotes `matmulLoops` -/

set_option linter.unusedSimpArgs false in
theorem matmul_denote (a b c : Nat) :
    matmul.denote (matmulArgs a b c) = (fun _ => HVector.nil) <$> matmulLoops 200 400 300 a b c := by
  unfold matmul matmulArgs
  -- 1. unfold the program and the op denotations
  simp only [simp_denote]
  simp only [Op.denote, Arith.Op.denote, Scf.Op.denote, HVector.split, Memref.Op.denote]
  -- 2. look up the operands in the valuations
  simp only [Ctxt.Valuation.ofHVector_cons, Ctxt.Valuation.ofHVector_nil, Ctxt.Valuation.cons_append,
      Ctxt.Valuation.nil_append, Ctxt.Valuation.cons_eval, Ctxt.Valuation.cons_zero, Ctxt.Var.last,
      HVector.getN, HVector.get]
  -- 3. turn each `scf.for` into a `forLoop`; the (empty) loop state disappears
  simp only [HVector.nil_append', Ctxt.Valuation.ofHVector_cons, Ctxt.Valuation.ofHVector_nil,
      Ctxt.Valuation.cons_eval, Ctxt.Valuation.cons_zero,
      scfFor_const 200 (by decide) (by decide), scfFor_const 300 (by decide) (by decide),
      scfFor_const 400 (by decide) (by decide)]
  -- 4. the loop bodies: indices, monad laws, and the results of loads in the valuations
  simp only [toIndices_two, bind_assoc, pure_bind, Ctxt.Valuation.ofHVector_cons,
    Ctxt.Valuation.ofHVector_nil, Ctxt.Valuation.cons_append, Ctxt.Valuation.nil_append,
    Ctxt.Valuation.cons_eval, Ctxt.Valuation.cons_zero, Shape.map₂,
    addiPoison_noflags, muliPoison_noflags']
  simp only [show Int.toNat 200 = 200 from rfl, show Int.toNat 300 = 300 from rfl,
    show Int.toNat 400 = 400 from rfl, BitVec.toNat_ofNat]
  -- 5. match the loops one level at a time
  unfold matmulLoops
  rw [forLoop_unit _ _ (fun i _ => midLoop 300 400 a b c i)]
  · simp
  intro i hi
  unfold midLoop
  rw [forLoop_unit _ _ (fun j _ => innerLoop 400 a b c i j)]
  · simp
  intro j hj
  unfold innerLoop
  rw [forLoop_unit _ _ (innerBody a b c i j)]
  · simp
  intro k hk
  -- 6. the innermost body: the indices are in range, so `BitVec.ofNat 64 k` round-trips
  have hi' : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (by omega)
  have hj' : j % 2 ^ 64 = j := Nat.mod_eq_of_lt (by omega)
  have hk' : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  simp only [hi', hj', hk', innerBody, map_bind, map_pure]
  rfl

/-! ## The theorem -/

/-- **The matmul program implements `matmulSpec`.**

If location `c` is different from `a` and `b`, and the three hold `i32` buffers of sizes
`200×400`, `400×300` and `200×300`, then the program does not hit UB, and its
only effect is to replace the contents of `C` by `C + A · B`: every other
location of the heap is unchanged. -/
theorem matmul_correct (h₀ : Heap) (a b c : Nat) (hac : a ≠ c) (hbc : b ≠ c)
    (A : Fin 200 → Fin 400 → IntW 32) (B : Fin 400 → Fin 300 → IntW 32)
    (C : Fin 200 → Fin 300 → IntW 32)
    (hA : h₀ a = some ⟨i32, [200, 400], A⟩)
    (hB : h₀ b = some ⟨i32, [400, 300], B⟩)
    (hC : h₀ c = some ⟨i32, [200, 300], C⟩) :
    (matmul.denote (matmulArgs a b c)).run h₀ =
      .ok (.nil, fun l => if l = c then some ⟨i32, [200, 300], matmulSpec C A B⟩ else h₀ l) := by
  rw [matmul_denote, StateT.run_map,
    MatmulLoops.matmulLoops_run h₀ a b c hac hbc A B C hA hB hC]
  rfl

end MLIRSem
