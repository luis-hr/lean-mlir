/-
Prints the axioms each main theorem depends on. None of them should list `sorryAx`:
  lake env lean SSA/Projects/MLIRSem/Axioms.lean
-/
import SSA.Projects.MLIRSem

-- Arithmetic
#print axioms Arith.addiPoison_comm
#print axioms Arith.addiPoison_assoc
#print axioms Arith.addiPoison_nsw_not_assoc

-- Case study 1: associativity of `arith.addi`
#print axioms MLIRSem.addition_prog_associative

-- Case study 2: dot product, vectorized vs. loop
#print axioms VectorD.dot_prod_equiv
#print axioms MLIRSem.dotLoop_eq_dotRed

-- Case study 3: array sum
#print axioms MLIRSem.arraySum_correct

-- Case study 4: dense matrix multiplication
#print axioms MatmulLoops.matmulLoops_run
#print axioms MLIRSem.matmul_correct
