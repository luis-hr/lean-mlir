import SSA.Projects.MLIRSem.Memref.Basic
import SSA.Projects.MLIRSem.Memref.Semantics
import SSA.Projects.MLIRSem.Memory

namespace Memref
open Builtin

def Op.effectKind : Op → EffectKind
  | .load _ => .impure
  | .store _ => .impure

@[simp, reducible]
def Op.sig : Op → List Ty
  | .load t => t.toTy :: t.IndexList
  | .store t => .shaped .scalar t.data :: t.toTy :: t.IndexList

def Op.outTy : Op → List Ty
  | .load t => [.shaped .scalar t.data]
  | .store _ => []

def toIndices : (l : List α) → HVector toType (l.map fun _ => indexTy)
  → Option (List Nat)
  | [],      .nil       => some []
  | _ :: tl, .cons x xs =>
    match (x : IntW index_def) with
    | .value i => (toIndices tl xs).map (List.cons i.toNat)
    | .poison  => none

def Op.denote : (o : Op) → HVector toType o.sig →
    o.effectKind.toMonad MemM (HVector toType o.outTy)
  | .load t, .cons ref idx => show MemM _ from do
      let some ind := toIndices t.sizes idx | throwUB
      let x ← loadMemory t.data ref ind
      pure [x]ₕ
  | .store t, .cons v (.cons ref idx) => show MemM _ from do
      let some ind := toIndices t.sizes idx | throwUB
      writeMemory t.data ref v ind
      pure .nil
