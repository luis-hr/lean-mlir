/-
Printing and parsing for the `memref` dialect (`memref.load`, `memref.store`).

Generic form, with memref types written as strings (see `Builtin/Syntax.lean`):
  %x = "memref.load"(%A, %i, %j) : (!"memref<?x400xi32>", index, index) -> i32
  "memref.store"(%x, %A, %i, %j) : (i32, !"memref<?x400xi32>", index, index) -> ()
-/
import SSA.Projects.MLIRSem.Memref.Dialect
import SSA.Projects.MLIRSem.Builtin.Syntax
import LeanMLIR

namespace Memref
open Builtin LeanMLIR MLIR.AST

def opName : Op → String
  | .load _  => "memref.load"
  | .store _ => "memref.store"

def printAttributes : Op → String
  | _ => ""

/-- Syntax → `Op`, given the operand types. The memref type (shape and element
    type) is read from the memref operand; there must be one `index` per dimension. -/
def parseOp (opStx : MLIR.AST.Op 0) (argTys : List Ty) : Except TransformError Op := do
  let checkIndices (dims : List (Option Nat)) (idx : List Ty) : Except TransformError Unit := do
    unless idx.length == dims.length && idx.all (· == indexTy) do
      throw <| .generic s!"{opStx.name}: expected one `index` operand per dimension"
  match opStx.name, argTys with
  | "memref.load", .memref dims elem :: idx =>
    checkIndices dims idx
    return .load ⟨dims, elem⟩
  | "memref.store", .shaped .scalar elem :: .memref dims elem' :: idx =>
    unless elem == elem' do
      throw <| .generic "memref.store: the value's type must be the memref's element type"
    checkIndices dims idx
    return .store ⟨dims, elem⟩
  | "memref.load", _  => throw <| .generic "memref.load: expected a memref and indices"
  | "memref.store", _ => throw <| .generic "memref.store: expected a value, a memref and indices"
  | name, _ => throw <| .unsupportedOp name

end Memref
