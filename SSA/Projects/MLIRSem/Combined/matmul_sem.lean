import SSA.Projects.MLIRSem.Arith.Semantics
import SSA.Projects.MLIRSem.Combined.Matmul

open Arith Builtin

def matmulSpec (C : Fin m → Fin p → IntW w) (A : Fin m → Fin n → IntW w)
    (B : Fin n → Fin p → IntW w) : Fin m → Fin p → IntW w :=
  fun i j => Fin.foldl n (fun s k => addiPoison {} s (muliPoison {} (A i k) (B k j))) (C i j)
