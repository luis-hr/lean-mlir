import SSA.Projects.MLIRSem.Builtin.Types
import SSA.Projects.MLIRSem.Builtin.Semantics

namespace Builtin

theorem Shape.ofDims_denote (ds : List Nat) (t : Type) :
    (Shape.ofDims ds).denote t = denoteVec ds t := by
  cases ds <;> rfl
