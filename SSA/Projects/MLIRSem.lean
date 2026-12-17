/-
MLIRSem: a denotational semantics for a fragment of MLIR (`arith`, `vector`, `scf`,
`memref`) in Lean, with case studies. Building this module builds the whole project:
  lake build SSA.Projects.MLIRSem

`Combined/Programs.lean` and `Memref/test.lean` are not imported here because they
define names that clash with other test files; build them separately.
-/
import SSA.Projects.MLIRSem.Arith.Basic
import SSA.Projects.MLIRSem.Arith.Dialect
import SSA.Projects.MLIRSem.Arith.Semantics
import SSA.Projects.MLIRSem.Arith.Syntax
import SSA.Projects.MLIRSem.Arith.theorems
import SSA.Projects.MLIRSem.Builtin.Semantics
import SSA.Projects.MLIRSem.Builtin.Syntax
import SSA.Projects.MLIRSem.Builtin.Types
import SSA.Projects.MLIRSem.Builtin.theorems
import SSA.Projects.MLIRSem.Combined.Dialect
import SSA.Projects.MLIRSem.Combined.Dot
import SSA.Projects.MLIRSem.Combined.DotTheorems
import SSA.Projects.MLIRSem.Combined.Loops
import SSA.Projects.MLIRSem.Combined.Matmul
import SSA.Projects.MLIRSem.Combined.MatmulLoops
import SSA.Projects.MLIRSem.Combined.MatmulTheorem
import SSA.Projects.MLIRSem.Combined.Syntax
import SSA.Projects.MLIRSem.Combined.addition_assoc
import SSA.Projects.MLIRSem.Combined.array_sum
import SSA.Projects.MLIRSem.Combined.matmul_sem
import SSA.Projects.MLIRSem.Combined.theorems
import SSA.Projects.MLIRSem.EffectM
import SSA.Projects.MLIRSem.Memory
import SSA.Projects.MLIRSem.Memref.Basic
import SSA.Projects.MLIRSem.Memref.Dialect
import SSA.Projects.MLIRSem.Memref.Semantics
import SSA.Projects.MLIRSem.Memref.Syntax
import SSA.Projects.MLIRSem.Memref.memref_dotprod
import SSA.Projects.MLIRSem.Misc
import SSA.Projects.MLIRSem.Scf.Basic
import SSA.Projects.MLIRSem.Scf.Dialect
import SSA.Projects.MLIRSem.Scf.Semantics
import SSA.Projects.MLIRSem.Scf.Syntax
import SSA.Projects.MLIRSem.VectorD.Basic
import SSA.Projects.MLIRSem.VectorD.Dialect
import SSA.Projects.MLIRSem.VectorD.Semantics
import SSA.Projects.MLIRSem.VectorD.Syntax
import SSA.Projects.MLIRSem.VectorD.theorems
