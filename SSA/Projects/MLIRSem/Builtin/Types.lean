import LeanMLIR.Framework
import LeanMLIR.Util
import LeanMLIR.Tactic.SimpSet
import LeanMLIR.Basic


namespace Builtin
abbrev index_def := 64


inductive Shape
  | scalar
  | vector : List Nat -> Shape -- for instance 3x4 vector. Hence the list
  deriving DecidableEq, Inhabited, Lean.ToExpr, Repr

inductive IntType
  | int : Nat -> IntType 
  | index : IntType
  deriving DecidableEq, Inhabited, Lean.ToExpr, Repr

inductive Scalar
  | int : IntType -> Scalar
--| float : FloatType -> S
  deriving DecidableEq, Inhabited, Lean.ToExpr, Repr

inductive Ty
  | shaped : Shape -> Scalar -> Ty
  | memref : List (Option Nat) -> Scalar -> Ty
  deriving DecidableEq, Inhabited, Lean.ToExpr, Repr

structure ShapedInt where
  shape : Shape
  val : IntType
  deriving DecidableEq, Inhabited, Lean.ToExpr, Repr

-- The type representing a memref with dimension [sizes] and type [data]
-- a None entry in the list represents a dynamic [?] dimension.
structure MemrefScalar where
  sizes : List (Option Nat)
  data : Scalar
  deriving DecidableEq, Inhabited, Lean.ToExpr, Repr

abbrev MemrefScalar.toTy (t : MemrefScalar) := Ty.memref t.sizes t.data

abbrev ShapedInt.toTy (t : ShapedInt) : Ty := .shaped t.shape (.int (t.val))

abbrev indexTy : Ty := .shaped .scalar (.int .index)

def MemrefScalar.IndexList (t : MemrefScalar) : List Ty :=
  t.sizes.map (fun _ => indexTy )

def IntType.width : IntType -> Nat
  | .int w => w
  | .index => index_def
