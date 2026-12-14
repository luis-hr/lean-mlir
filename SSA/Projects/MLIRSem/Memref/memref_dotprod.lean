import SSA.Projects.MLIRSem.Memref.Dialect
import SSA.Projects.MLIRSem.Arith.Semantics

namespace Memref
open Builtin LeanMLIR

/-! ## Setup -/

abbrev i32 : Scalar := .int (.int 32)

