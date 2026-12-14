/-
Parsing and printing of the builtin types, shared by every dialect in this project.
Each dialect's `DialectParse` instance uses `mkTy := Builtin.mkTy`.
-/
import SSA.Projects.MLIRSem.Builtin.Types
import SSA.Projects.MLIRSem.Builtin.Semantics
import LeanMLIR

namespace Builtin
open LeanMLIR MLIR.AST

/-! ## Printing -/

instance : ToString IntType where
  toString
  | .index => "index"
  | .int n => s!"i{n}"

instance : ToString Scalar where
  toString
  | .int s => toString s

instance : ToString Ty where
  toString
    | .shaped .scalar s => toString s
    | .shaped (.vector ds) (.int (.int w)) =>
        s!"vector<{"x".intercalate (ds.map toString)}xi{w}>"
    | .shaped (.vector ds) (.int .index) =>
        s!"vector<{"x".intercalate (ds.map toString)}xindex>"
    | .memref l s =>
       let s' := l |> List.map (fun opt => match opt with | .none => "?" | .some n => toString n)
         |> "x".intercalate
       if l.isEmpty then s!"memref<{toString s}>" else s!"memref<{s'}x{toString s}>"

/-! ## Helpers -/

/-- The integer-like type an op works on, read from its first operand. -/
def Ty.toShapedInt? : Ty → Option ShapedInt
  | .shaped s (.int it) => some ⟨s, it⟩
  | .memref _ _ => none

/-! ### Vector types

The generic parser has no working `vector<…>` type syntax (its `vector` macro in
`GenericParser.lean` expands to an undefined `builtin.vector`, and MLIR's `4x8xi32`
does not tokenize well in Lean). As a stopgap, write vector types as strings:
`!"vector<4xi32>"`. The parser hands these to `mkTy` as `MLIRType.undefined s`. -/

/-- Split `["4", "8", "i32"]` into the leading numeric dims and the rest. -/
def splitDims : List String → List Nat × List String
  | p :: ps => match p.toNat? with
    | some n => let (ds, rest) := splitDims ps; (n :: ds, rest)
    | none   => ([], p :: ps)
  | [] => ([], [])

/-- Decode `"vector<4x8xi32>"` into dims `[4, 8]` and element width `32`. -/
def parseVectorStr (s : String) : Option (List Nat × Nat) := do
  guard (s.startsWith "vector<" && s.endsWith ">")
  let body := ((s.drop 7).dropEnd 1).toString
  let (dims, rest) := splitDims (body.splitOn "x")
  let elem := "x".intercalate rest
  guard (elem.startsWith "i")
  let w ← (elem.drop 1).toString.toNat?
  return (dims, w)

/-! ### Memref types

Like vector types, memref types are written as strings: `!"memref<?x400xi32>"`.
A `?` is a dynamic dimension (`none`). -/

/-- Decode an element type: `iN` or `index`. -/
def parseScalarStr (s : String) : Option Scalar :=
  if s == "index" then some (.int .index)
  else if s.startsWith "i" then (fun w => .int (.int w)) <$> (s.drop 1).toString.toNat?
  else none

/-- Split `["?", "400", "i32"]` into the leading dims (`?` = `none`) and the rest. -/
def splitMemDims : List String → List (Option Nat) × List String
  | p :: ps =>
    if p == "?" then let (ds, rest) := splitMemDims ps; (none :: ds, rest)
    else match p.toNat? with
      | some n => let (ds, rest) := splitMemDims ps; (some n :: ds, rest)
      | none   => ([], p :: ps)
  | [] => ([], [])

/-- Decode `"memref<?x400xi32>"` into dims `[none, some 400]` and element type `i32`. -/
def parseMemrefStr (s : String) : Option (List (Option Nat) × Scalar) := do
  guard (s.startsWith "memref<" && s.endsWith ">")
  let body := ((s.drop 7).dropEnd 1).toString
  let (dims, rest) := splitMemDims (body.splitOn "x")
  let elem ← parseScalarStr ("x".intercalate rest)
  return (dims, elem)

/-! ## Parsing -/

/-- Parse a generic-syntax MLIR type into a builtin `Ty`.
    Supports `iN`, `index`, and (as strings) `!"vector<…xiN>"` and `!"memref<…>"`. -/
def mkTy : MLIRType φ → Except TransformError Ty
  | .int .Signless (.concrete w) => return .shaped .scalar (.int (.int w))
  | .index => return .shaped .scalar (.int .index)
  | .undefined s => match parseVectorStr s, parseMemrefStr s with
    | some (dims, w), _ => return .shaped (.vector dims) (.int (.int w))
    | none, some (dims, elem) => return .memref dims elem
    | none, none => throw .unsupportedType
  | _ => throw .unsupportedType

/-- Print a (possibly multi-dimensional) vector of integers as nested lists. -/
def reprVec : (ds : List Nat) → denoteVec ds (IntW w) → String
  | [],      x => toString (show PoisonOr (BitVec w) from x)
  | _ :: tl, v => "[" ++ ", ".intercalate ((List.finRange _).map fun i => reprVec tl (v i)) ++ "]"

instance : ∀ t : Ty, Repr (TyDenote.toType t)
  | .shaped .scalar (.int _) =>
      ⟨fun x _ => toString (show PoisonOr (BitVec _) from x)⟩
  | .shaped (.vector ds) (.int it) =>
      ⟨fun x _ => reprVec (w := it.width) ds x⟩
  | .memref _ _ =>
      ⟨fun x _ => s!"ref {(show Nat from x)}"⟩
end Builtin
