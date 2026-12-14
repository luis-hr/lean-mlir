import SSA.Projects.MLIRSem.Arith.Semantics

open Builtin
namespace Arith

theorem umulOverflow_comm (a b : BitVec w) :
  a.umulOverflow b = b.umulOverflow a :=
  by
  simp [BitVec.umulOverflow, Nat.mul_comm]

theorem smulOverflow_comm (a b : BitVec w) :
  BitVec.smulOverflow a b = b.smulOverflow a :=
  by
  simp [BitVec.smulOverflow, Int.mul_comm]

theorem muliPoison_comm (x y : IntW w) (f : IntegerOverflowFlags) :
    muliPoison f x y  = muliPoison f y x  := by
  unfold IntW at x y
  cases x <;> cases y <;> simp [muliPoison, BitVec.mul_comm, smulOverflow_comm, umulOverflow_comm]

theorem saddOverflow_comm (a b : BitVec w) : a.saddOverflow b = b.saddOverflow a := by
  simp [BitVec.saddOverflow, Int.add_comm]

theorem uaddOverflow_comm (a b : BitVec w) : a.uaddOverflow b = b.uaddOverflow a := by
  simp [BitVec.uaddOverflow, Nat.add_comm]

/-- `addi` is commutative, for every setting of the `nsw`/`nuw` flags. -/
theorem addiPoison_comm (x y : IntW w) (f : IntegerOverflowFlags) :
    addiPoison f x y = addiPoison f y x := by
  unfold IntW at x y
  cases x <;> cases y <;>
    simp [addiPoison, BitVec.add_comm, saddOverflow_comm, uaddOverflow_comm]

theorem uaddOverflow_iff (a b : BitVec w) :
    a.uaddOverflow b = true ↔ 2 ^ w ≤ a.toNat + b.toNat := by
  simp [BitVec.uaddOverflow]

/-- `addi` is associative when the `nsw` flag is not set (with or without `nuw`).
With `nsw` it is not: see `addiPoison_nsw_not_assoc`. -/
theorem addiPoison_assoc (x y z : IntW w) (f : Arith.IntegerOverflowFlags) (hf : f.nsw = false) :
    addiPoison f (addiPoison f x y) z = addiPoison f x (addiPoison f y z) := by
  obtain ⟨nsw, nuw⟩ := f
  subst hf
  unfold IntW at x y z
  cases nuw
  · cases x <;> cases y <;> cases z <;> simp [addiPoison, BitVec.add_assoc]
  · cases x <;> cases y <;> cases z <;> simp [addiPoison]
    rename_i a b c
    have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
    simp only [uaddOverflow_iff, BitVec.toNat_add]
    by_cases hab : 2 ^ w ≤ a.toNat + b.toNat
    · -- `a + b` overflows; then `b + c` or `a + (b + c)` overflows too
      by_cases hbc : 2 ^ w ≤ b.toNat + c.toNat
      · simp [hab, hbc]
      · rw [Nat.mod_eq_of_lt (by omega : b.toNat + c.toNat < 2 ^ w)]
        simp [hab, hbc, show 2 ^ w ≤ a.toNat + (b.toNat + c.toNat) by omega]
    · rw [Nat.mod_eq_of_lt (by omega : a.toNat + b.toNat < 2 ^ w)]
      by_cases hbc : 2 ^ w ≤ b.toNat + c.toNat
      · simp [hab, hbc, show 2 ^ w ≤ a.toNat + b.toNat + c.toNat by omega]
      · rw [Nat.mod_eq_of_lt (by omega : b.toNat + c.toNat < 2 ^ w)]
        by_cases habc : 2 ^ w ≤ a.toNat + b.toNat + c.toNat
        · simp [hab, hbc, habc, show 2 ^ w ≤ a.toNat + (b.toNat + c.toNat) by omega]
        · simp [hab, hbc, habc, show ¬ 2 ^ w ≤ a.toNat + (b.toNat + c.toNat) by omega,
            BitVec.add_assoc]

/-- With `nsw`, `addi` is not associative: `(127 + 1) + (-1)` overflows in the first
addition, while `127 + (1 + (-1))` does not. -/
theorem addiPoison_nsw_not_assoc :
    ∃ x y z : IntW 8,
      addiPoison {nsw := true} (addiPoison {nsw := true} x y) z ≠
        addiPoison {nsw := true} x (addiPoison {nsw := true} y z) :=
  ⟨.value 127#8, .value 1#8, .value 255#8, by decide⟩
