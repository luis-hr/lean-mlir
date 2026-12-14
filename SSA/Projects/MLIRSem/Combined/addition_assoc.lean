import SSA.Projects.MLIRSem.Combined.Syntax
import SSA.Projects.MLIRSem.Arith.theorems

namespace MLIRSem
open Builtin LeanMLIR

def ex0 := [mlirsem_com| {
  ^bb0(%a : i32, %b : i32, %c : i32):
    %0 = "arith.addi"(%a, %b) : (i32, i32) -> i32
    %1 = "arith.addi"(%0, %c) : (i32, i32) -> i32
    "return"(%1) : (i32) -> ()
  }]

def ex1 := [mlirsem_com| {
  ^bb0(%a : i32, %b : i32, %c : i32):
    %0 = "arith.addi"(%b, %c) : (i32, i32) -> i32
    %1 = "arith.addi"(%a, %0) : (i32, i32) -> i32
    "return"(%1) : (i32) -> ()
  }]

/-- The two programs are equivalent: `addi` without flags is associative. -/
theorem addition_prog_associative : ex0.denote = ex1.denote := by
  funext V
  unfold ex0 ex1
  simp only [simp_denote]
  simp only [Op.denote, Arith.Op.denote, Shape.map₂, HVector.getN, HVector.get]
  simp only [Ctxt.Valuation.ofHVector_cons, Ctxt.Valuation.ofHVector_nil, Ctxt.Valuation.cons_append,
    Ctxt.Valuation.nil_append, Ctxt.Valuation.cons_eval, Ctxt.Valuation.cons_zero, Ctxt.Var.last]
  rw [Arith.addiPoison_assoc _ _ _ _ rfl]
