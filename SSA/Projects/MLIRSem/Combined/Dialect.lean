/-
The combined dialect: one `Op` type containing the ops of every dialect,
so that a single program (`Com`) can mix them.

It defines no semantics of its own: every function just delegates to the
dialect the op came from. Because all dialects share `Builtin.Ty`, no type or
value conversions are needed.

The monad is `MemM` (heap + UB), since `memref` ops access memory. `arith`,
`vector` and `scf` are generic in their monad, so they run in `MemM` unchanged.
-/
import SSA.Projects.MLIRSem.Arith.Dialect
import SSA.Projects.MLIRSem.VectorD.Dialect
import SSA.Projects.MLIRSem.Scf.Dialect
import SSA.Projects.MLIRSem.Memref.Dialect

namespace MLIRSem
open Builtin LeanMLIR

inductive Op
  | arith  (o : Arith.Op)
  | vector (o : VectorD.Op)
  | scf    (o : Scf.Op)
  | memref (o : Memref.Op)
  deriving DecidableEq, Inhabited, Lean.ToExpr, Repr

@[simp, reducible]
def Op.sig : Op → List Ty
  | .arith o  => o.sig
  | .vector o => o.sig
  | .scf o    => o.sig
  | .memref o => o.sig

/-- Only `scf` ops have regions. -/
@[simp, reducible]
def Op.regSig : Op → RegionSignature Ty
  | .arith _  => []
  | .vector _ => []
  | .scf o    => o.regSig
  | .memref _ => []

def Op.outTy : Op → List Ty
  | .arith o  => o.outTy
  | .vector o => o.outTy
  | .scf o    => o.outTy
  | .memref o => o.outTy

def Op.effectKind : Op → EffectKind
  | .arith o  => o.effectKind
  | .vector o => o.effectKind
  | .scf o    => o.effectKind
  | .memref o => o.effectKind

/-- `regs` holds the denotations of the op's regions (empty unless the op is `scf`). -/
def Op.denote :
    (o : Op) → HVector toType o.sig →
    HVector (fun t => t.1.Valuation → MemM (HVector toType t.2)) o.regSig →
    o.effectKind.toMonad MemM (HVector toType o.outTy)
  | .arith o,  args, _    => Arith.Op.denote (m := MemM) o args
  | .vector o, args, _    => VectorD.Op.denote (m := MemM) o args
  | .scf o,    args, regs => Scf.Op.denote (m := MemM) o args regs
  | .memref o, args, _    => Memref.Op.denote o args

abbrev MLIRSemDialect : Dialect where
  Op := Op
  Ty := Ty
  m  := MemM

instance : DialectSignature MLIRSemDialect where
  signature o := ⟨o.sig, o.regSig, o.outTy, o.effectKind⟩

instance : DialectDenote MLIRSemDialect where
  denote o args regs := o.denote args regs

/-- Run a program's denotation from the given heap (empty by default), and keep
    only the result. For `#eval`: `#eval runMem (prog.denote inputs)`. -/
def runMem (prog : MemM α) (heap : Heap := fun _ => none) : UBM α :=
  prog.run' heap

end MLIRSem
