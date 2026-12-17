import SSA.Projects.MLIRSem.VectorD.Semantics

namespace VectorD

open Builtin

def reduceAddPoison' (x : Fin n -> IntW m)
  (init : IntW m := .value (0#m)) :
  IntW m :=
  Fin.foldl n (fun acc i => addPoison (x i) acc ) init

-- This is the product definition presented in the artifact.
-- It is equivalent to the next, as shown in dot_prod_equiv
def dot_prod' (x : Fin n -> IntW m) (y : Fin n -> IntW m) : IntW m :=
  Fin.foldl n (fun acc i => addPoison acc (mulPoison (x i)  (y i))) (.value 0)

def dot_prod (x : Fin n -> IntW m) (y : Fin n -> IntW m) : IntW m :=
  let prod := fun (i : Fin n)  => mulPoison (x i)  (y i)
  reduceAddPoison prod

theorem addPoison_comm (a b : IntW w) : addPoison a b = addPoison b a := by
  unfold IntW at a b
  cases a <;> cases b <;> simp [addPoison, BitVec.add_comm]

/-- The two definitions of the dot product agree: they differ only in the order of
the operands of each addition. -/
theorem dot_prod_equiv (x y : Fin n -> IntW m) : dot_prod x y = dot_prod' x y := by
  simp only [dot_prod, dot_prod', reduceAddPoison]
  congr 1
  funext acc i
  exact addPoison_comm _ _

theorem mulPoison_comm (a b : IntW w) : mulPoison a b = mulPoison b a := by
  unfold IntW at a b
  cases a <;> cases b <;> simp [mulPoison, BitVec.mul_comm]

theorem dot_prod_comm (x : Fin n -> IntW m) (y : Fin n -> IntW m) :
  dot_prod x y = dot_prod y x := by
  simp only [dot_prod, mulPoison_comm]
