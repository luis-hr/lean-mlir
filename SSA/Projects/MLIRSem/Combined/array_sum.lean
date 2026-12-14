
import SSA.Projects.MLIRSem.Combined.Syntax
import SSA.Projects.MLIRSem.Arith.Semantics
-- for `scfFor_const`, `HVector.nil_append'` and `MatmulLoops.i32`
import SSA.Projects.MLIRSem.Combined.MatmulTheorem

open Builtin

def array_sum (arr : Fin n -> IntW m) : IntW m :=
  Fin.foldl n (fun acc i => Arith.addiPoison {} acc (arr i)) (.value 0)

/-!
# Array sum

The MLIR program `arraySum` sums a buffer of 400 `i32`s with an `scf.for` loop
whose `iter_args` carries the accumulator. `arraySum_correct` proves that it
computes `array_sum`, in two parts (as for matmul):
1. `ArraySum.sumLoop_run`: a plain Lean loop over the heap computes `array_sum`,
   for any length `n`, by induction with the invariant "after `k` iterations the
   accumulator is the sum of the first `k` elements".
2. `MLIRSem.arraySum_denote`: the parsed program denotes that loop, for `n = 400`.
-/

namespace MLIRSem
open LeanMLIR

def arraySum := [mlirsem_com| {
  ^entry(%A : !"memref<?xi32>"):
    %c400   = "arith.constant"() <{value = 400 : index}> : () -> index
    %c0     = "arith.constant"() <{value = 0 : index}> : () -> index
    %c1     = "arith.constant"() <{value = 1 : index}> : () -> index
    %c0_i32 = "arith.constant"() <{value = 0 : i32}> : () -> i32
    %0 = "scf.for"(%c0, %c400, %c1, %c0_i32, %A) ({
      ^bb0(%i : index, %acc : i32, %A : !"memref<?xi32>"):
        %1 = "memref.load"(%A, %i) : (!"memref<?xi32>", index) -> i32
        %2 = "arith.addi"(%acc, %1) : (i32, i32) -> i32
        "scf.yield"(%2) : (i32) -> ()
    }) : (index, index, index, i32, !"memref<?xi32>") -> i32
    "func.return"(%0) : (i32) -> ()
  }]
end MLIRSem

namespace ArraySum
open Scf
open MatmulLoops (i32)

/-- One iteration: `acc + A[k]`. -/
def sumBody (a : Nat) (k : Nat) (acc : IntW 32) : MemM (IntW 32) := do
  let x ← loadMemory i32 a [k]
  pure (Arith.addiPoison {} acc x)

def sumLoop (n a : Nat) : MemM (IntW 32) := forLoop n id (sumBody a) (.value 0)

theorem load_1d (h : Heap) (l : Nat) (D : Fin r → IntW 32)
    (hl : h l = some ⟨i32, [r], D⟩) (k : Nat) (hk : k < r) :
    (loadMemory i32 l [k]).run h = .ok (D ⟨k, hk⟩, h) := by
  simp [loadMemory, hl, readVec, hk]
  rfl

/-- The sum of the first `k` elements. -/
def sumUpTo (A : Fin n → IntW 32) : Nat → IntW 32
  | 0 => .value 0
  | k + 1 => if hk : k < n then Arith.addiPoison {} (sumUpTo A k) (A ⟨k, hk⟩) else sumUpTo A k

/-- Loop invariant: after `k` iterations the accumulator is `sumUpTo A k`
    and the heap is unchanged. -/
theorem forLoop_sum (h : Heap) (a : Nat) (A : Fin n → IntW 32)
    (hA : h a = some ⟨i32, [n], A⟩) :
    ∀ k ≤ n, (forLoop k id (sumBody a) (.value 0)).run h = .ok (sumUpTo A k, h) := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (by omega)
    unfold forLoop at ih' ⊢
    rw [List.range_succ, List.foldlM_append]
    simp only [StateT.run_bind, List.foldlM_cons, List.foldlM_nil, bind_pure]
    rw [ih']
    simp only [id, sumBody, StateT.run_bind, StateT.run_pure]
    simp only [bind, Except.bind]
    rw [load_1d h a A hA k (by omega)]
    simp [sumUpTo, show k < n by omega]
    rfl

theorem sumUpTo_eq_foldl (A : Fin n → IntW 32) :
    ∀ k (hk : k ≤ n), sumUpTo A k =
      Fin.foldl k (fun acc (t : Fin k) => Arith.addiPoison {} acc (A (t.castLE hk))) (.value 0)
  | 0, _ => by simp [sumUpTo]
  | k + 1, hk => by
    rw [Fin.foldl_succ_last, sumUpTo, dif_pos (by omega), sumUpTo_eq_foldl A k (by omega)]
    rfl

/-- **The loop computes `array_sum`, for any length `n`**, and leaves the heap unchanged. -/
theorem sumLoop_run (h : Heap) (a : Nat) (A : Fin n → IntW 32)
    (hA : h a = some ⟨i32, [n], A⟩) :
    (sumLoop n a).run h = .ok (array_sum A, h) := by
  rw [sumLoop, forLoop_sum h a A hA n (Nat.le_refl n), sumUpTo_eq_foldl A n (Nat.le_refl n)]
  rfl

end ArraySum

namespace MLIRSem
open LeanMLIR
open ArraySum (sumLoop sumBody)

/-- The argument `^entry(%A)`: a reference to location `a`. -/
def arraySumArgs (a : Nat) : Ctxt.Valuation (Ctxt.ofList [Ty.memref [none] (.int (.int 32))]) :=
  Ctxt.Valuation.ofHVector [a]ₕ

theorem toIndices_one (s : Option Nat) (i : BitVec 64) :
    Memref.toIndices [s] (PoisonOr.value i ::ₕ .nil) = some [i.toNat] := rfl

/-- A loop whose state is a single value is a loop over that value. -/
theorem forLoop_single [Monad m] [LawfulMonad m] {A : α → Type} {t : α} (n : Nat)
    (f : Nat → HVector A [t] → m (HVector A [t])) (g : Nat → A t → m (A t))
    (h : ∀ k < n, ∀ s, f k [s]ₕ = (fun r => [r]ₕ) <$> g k s) (x : A t) :
    Scf.forLoop n id f [x]ₕ = (fun r => [r]ₕ) <$> Scf.forLoop n id g x := by
  unfold Scf.forLoop
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append, List.foldlM_append,
      ih (fun k hk => h k (by omega))]
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, id, map_bind, bind_map_left]
    congr 1; funext s
    exact h n (by omega) s

set_option linter.unusedSimpArgs false in
/-- Part 2: the parsed program denotes `sumLoop 400`. -/
theorem arraySum_denote (a : Nat) :
    arraySum.denote (arraySumArgs a) =
      (fun r => ([r]ₕ : HVector toType [Ty.shaped .scalar (.int (.int 32))])) <$> sumLoop 400 a := by
  unfold arraySum arraySumArgs
  simp only [simp_denote]
  simp only [Op.denote, Arith.Op.denote, Scf.Op.denote, HVector.split, Memref.Op.denote]
  simp only [Ctxt.Valuation.ofHVector_cons, Ctxt.Valuation.ofHVector_nil, Ctxt.Valuation.cons_append,
      Ctxt.Valuation.nil_append, Ctxt.Valuation.cons_eval, Ctxt.Valuation.cons_zero, Ctxt.Var.last,
      HVector.getN, HVector.get]
  simp only [HVector.nil_append', Ctxt.Valuation.ofHVector_cons, Ctxt.Valuation.ofHVector_nil,
      Ctxt.Valuation.cons_eval, Ctxt.Valuation.cons_zero,
      scfFor_const 400 (by decide) (by decide)]
  simp only [toIndices_one, bind_assoc, pure_bind, Ctxt.Valuation.ofHVector_cons,
    Ctxt.Valuation.ofHVector_nil, Ctxt.Valuation.cons_append, Ctxt.Valuation.nil_append,
    Ctxt.Valuation.cons_eval, Ctxt.Valuation.cons_zero, Shape.map₂]
  simp only [show Int.toNat 400 = 400 from rfl, BitVec.toNat_ofNat]
  have h0 : BitVec.ofInt (IntType.int 32).width 0 = 0#32 := by decide
  rw [h0]
  unfold sumLoop
  rw [forLoop_single (A := toType) (t := Ty.shaped .scalar (.int (.int 32))) _ _ (sumBody a)]
  · simp only [map_eq_pure_bind, bind_assoc, pure_bind, Ctxt.Valuation.ofHVector_cons,
      Ctxt.Valuation.ofHVector_nil, Ctxt.Valuation.cons_append, Ctxt.Valuation.nil_append,
      Ctxt.Valuation.cons_zero]
    rfl
  intro k hk s
  have hk' : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  simp only [hk', sumBody, HVector.append, Ctxt.Valuation.ofHVector_cons, Ctxt.Valuation.ofHVector_nil,
    Ctxt.Valuation.cons_eval, Ctxt.Valuation.cons_zero, map_bind, map_pure]

/-- **The array-sum program implements `array_sum`.** If location `a` holds a
buffer of 400 `i32`s, the program returns their sum (mod 2^32) without
undefined behavior, and leaves the heap unchanged. -/
theorem arraySum_correct (h : Heap) (a : Nat) (A : Fin 400 → IntW 32)
    (hA : h a = some ⟨MatmulLoops.i32, [400], A⟩) :
    (arraySum.denote (arraySumArgs a)).run h = .ok ([array_sum A]ₕ, h) := by
  rw [arraySum_denote, StateT.run_map, ArraySum.sumLoop_run h a A hA]
  rfl

end MLIRSem

/-! ## An abstract model over lists of integers -/

namespace ArraySum
open MatmulLoops (i32)

def sumZ' : List Int -> Int
  | [] => 0
  | x :: xs => x + sumZ' xs

/-- The abstract model: a sum of mathematical integers. -/
def sumZ (l : List Int) : Int := l.sum

end ArraySum
