import SSA.Projects.MLIRSem.VectorD.Basic
import SSA.Projects.MLIRSem.VectorD.Semantics
import SSA.Projects.MLIRSem.EffectM
import SSA.Projects.MLIRSem.Misc
import SSA.Projects.MLIRSem.Builtin.theorems
import LeanMLIR

open LeanMLIR
open Builtin

namespace VectorD





@[simp, reducible]
def Op.sig : Op -> List Ty
  | .reduce length t true .add =>
    [.shaped (.vector [length]) t, .shaped .scalar t]
  | .reduce length t false .add =>
    [.shaped (.vector [length]) t ]
  | .reduce length t true .mul =>
    [.shaped (.vector [length]) t, .shaped .scalar t]
  | .reduce length t false .mul =>
    [.shaped (.vector [length]) t]
  | .extract dims t din_pos => .shaped (.vector dims) t :: compute_dyn_ind din_pos

def Op.outTy : Op -> List Ty
  | .reduce _ t _ _ => [.shaped .scalar t]
  | .extract dims t din_pos => [.shaped (Shape.ofDims (dims.drop din_pos.length)) t]

#eval ((Op.extract [10, 10, 10] (.int .index) [some 1]).outTy)

def Op.effectKind : Op -> EffectKind
  | .reduce _ _ _ .mul => .pure
  | .reduce _ _ _ .add => .pure
  | .extract _ _ _  => .pure

def Op.denote [Monad m] [HasUB m] : (o : Op) → HVector toType o.sig → o.effectKind.toMonad m (HVector toType o.outTy)
  | .reduce length (.int _) true .add, args => [reduceAddPoison (args.getN 0) (args.getN 1)]ₕ
  | .reduce length (.int _) false .add, args => [reduceAddPoison (args.getN 0)]ₕ
  | .reduce length (.int _) true .mul, args => [reduceMulPoison (args.getN 0) (args.getN 1)]ₕ
  | .reduce length (.int _) false .mul, args => [reduceMulPoison (args.getN 0)]ₕ
  | .extract dims t pos, .cons v dyn =>
      -- the dimensions that remain after extracting
      let rest := dims.drop pos.length
      -- the dynamic positions (the `index` operands), as a plain list
      let dynPos := dynOperands pos dyn
      -- the extracted element or sub-vector, poison on a bad position
      let result : denoteVec rest t.denote := extractVecPoison dims pos dynPos v
      -- the result type is `Shape.ofDims rest`, which denotes the same type
      let h : denoteVec rest t.denote = (Shape.ofDims rest).denote t.denote :=
        (Shape.ofDims_denote rest _).symm
      [cast h result]ₕ


abbrev VectorDialect : Dialect where
  Op := Op
  Ty := Ty
  m  := UBM

instance : DialectSignature VectorDialect where
  signature o := ⟨o.sig, [], o.outTy, o.effectKind⟩

instance : DialectDenote VectorDialect where
  denote o args _ := o.denote (m := UBM) args
