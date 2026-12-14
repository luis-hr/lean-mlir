import SSA.Projects.MLIRSem.Combined.Syntax

namespace MLIRSem
open Builtin LeanMLIR

/-- `C[200][300] += A[200][400] · B[400][300]`. -/
def matmul := [mlirsem_com| {
  ^entry(%A : !"memref<?x400xi32>", %B : !"memref<?x300xi32>", %C : !"memref<?x300xi32>"):
    %c0   = "arith.constant"() <{value = 0 : index}> : () -> index
    %c1   = "arith.constant"() <{value = 1 : index}> : () -> index
    %c200 = "arith.constant"() <{value = 200 : index}> : () -> index
    "scf.for"(%c0, %c200, %c1, %A, %B, %C) ({
      ^bb0(%i : index, %A : !"memref<?x400xi32>", %B : !"memref<?x300xi32>", %C : !"memref<?x300xi32>"):
        %c0   = "arith.constant"() <{value = 0 : index}> : () -> index
        %c1   = "arith.constant"() <{value = 1 : index}> : () -> index
        %c300 = "arith.constant"() <{value = 300 : index}> : () -> index
        "scf.for"(%c0, %c300, %c1, %A, %B, %C, %i) ({
          ^bb0(%j : index, %A : !"memref<?x400xi32>", %B : !"memref<?x300xi32>", %C : !"memref<?x300xi32>", %i : index):
            %c0   = "arith.constant"() <{value = 0 : index}> : () -> index
            %c1   = "arith.constant"() <{value = 1 : index}> : () -> index
            %c400 = "arith.constant"() <{value = 400 : index}> : () -> index
            "scf.for"(%c0, %c400, %c1, %A, %B, %C, %i, %j) ({
              ^bb0(%k : index, %A : !"memref<?x400xi32>", %B : !"memref<?x300xi32>", %C : !"memref<?x300xi32>", %i : index, %j : index):
                %0 = "memref.load"(%A, %i, %k) : (!"memref<?x400xi32>", index, index) -> i32
                %1 = "memref.load"(%B, %k, %j) : (!"memref<?x300xi32>", index, index) -> i32
                %2 = "arith.muli"(%0, %1) : (i32, i32) -> i32
                %3 = "memref.load"(%C, %i, %j) : (!"memref<?x300xi32>", index, index) -> i32
                %4 = "arith.addi"(%3, %2) : (i32, i32) -> i32
                "memref.store"(%4, %C, %i, %j) : (i32, !"memref<?x300xi32>", index, index) -> ()
                "scf.yield"() : () -> ()
            }) : (index, index, index, !"memref<?x400xi32>", !"memref<?x300xi32>", !"memref<?x300xi32>", index, index) -> ()
            "scf.yield"() : () -> ()
        }) : (index, index, index, !"memref<?x400xi32>", !"memref<?x300xi32>", !"memref<?x300xi32>", index) -> ()
        "scf.yield"() : () -> ()
    }) : (index, index, index, !"memref<?x400xi32>", !"memref<?x300xi32>", !"memref<?x300xi32>") -> ()
    "func.return"() : () -> ()
  }]

/-! ## A small instance, for testing

The same program with sizes `C[2][3] += A[2][4] · B[4][3]`. (Running the full-size
program in `#eval` would take 24 million iterations.) -/

def matmulSmall := [mlirsem_com| {
  ^entry(%A : !"memref<?x4xi32>", %B : !"memref<?x3xi32>", %C : !"memref<?x3xi32>"):
    %c0 = "arith.constant"() <{value = 0 : index}> : () -> index
    %c1 = "arith.constant"() <{value = 1 : index}> : () -> index
    %c2 = "arith.constant"() <{value = 2 : index}> : () -> index
    "scf.for"(%c0, %c2, %c1, %A, %B, %C) ({
      ^bb0(%i : index, %A : !"memref<?x4xi32>", %B : !"memref<?x3xi32>", %C : !"memref<?x3xi32>"):
        %c0 = "arith.constant"() <{value = 0 : index}> : () -> index
        %c1 = "arith.constant"() <{value = 1 : index}> : () -> index
        %c3 = "arith.constant"() <{value = 3 : index}> : () -> index
        "scf.for"(%c0, %c3, %c1, %A, %B, %C, %i) ({
          ^bb0(%j : index, %A : !"memref<?x4xi32>", %B : !"memref<?x3xi32>", %C : !"memref<?x3xi32>", %i : index):
            %c0 = "arith.constant"() <{value = 0 : index}> : () -> index
            %c1 = "arith.constant"() <{value = 1 : index}> : () -> index
            %c4 = "arith.constant"() <{value = 4 : index}> : () -> index
            "scf.for"(%c0, %c4, %c1, %A, %B, %C, %i, %j) ({
              ^bb0(%k : index, %A : !"memref<?x4xi32>", %B : !"memref<?x3xi32>", %C : !"memref<?x3xi32>", %i : index, %j : index):
                %0 = "memref.load"(%A, %i, %k) : (!"memref<?x4xi32>", index, index) -> i32
                %1 = "memref.load"(%B, %k, %j) : (!"memref<?x3xi32>", index, index) -> i32
                %2 = "arith.muli"(%0, %1) : (i32, i32) -> i32
                %3 = "memref.load"(%C, %i, %j) : (!"memref<?x3xi32>", index, index) -> i32
                %4 = "arith.addi"(%3, %2) : (i32, i32) -> i32
                "memref.store"(%4, %C, %i, %j) : (i32, !"memref<?x3xi32>", index, index) -> ()
                "scf.yield"() : () -> ()
            }) : (index, index, index, !"memref<?x4xi32>", !"memref<?x3xi32>", !"memref<?x3xi32>", index, index) -> ()
            "scf.yield"() : () -> ()
        }) : (index, index, index, !"memref<?x4xi32>", !"memref<?x3xi32>", !"memref<?x3xi32>", index) -> ()
        "scf.yield"() : () -> ()
    }) : (index, index, index, !"memref<?x4xi32>", !"memref<?x3xi32>", !"memref<?x3xi32>") -> ()
    "func.return"() : () -> ()
  }]

/-- An `i32` buffer of the given size, with element `[r, c] = f r c`. -/
def buf2 (rows cols : Nat) (f : Nat → Nat → Int) : Buffer :=
  ⟨.int (.int 32), [rows, cols], fun r c => PoisonOr.value (BitVec.ofInt 32 (f r.val c.val))⟩

/-- A = [[1,2,3,4],[5,6,7,8]], B[k][j] = k + j, C = 0; at locations 0, 1, 2. -/
def heap0 : Heap := fun l =>
  if l = 0 then some (buf2 2 4 fun r c => 4 * r + c + 1)
  else if l = 1 then some (buf2 4 3 fun k j => k + j)
  else if l = 2 then some (buf2 2 3 fun _ _ => 0)
  else none

/-- The arguments `^entry(%A, %B, %C)`: references to locations 0, 1, 2
    (in reverse, since the last block argument is variable 0). -/
def refs : Ctxt.Valuation (Ctxt.ofList [Ty.memref [none, some 3] (.int (.int 32)),
    Ty.memref [none, some 3] (.int (.int 32)), Ty.memref [none, some 4] (.int (.int 32))]) :=
  Ctxt.Valuation.ofHVector [(2 : Nat), (1 : Nat), (0 : Nat)]ₕ

/-- Print the contents of the `i32` buffer at a location. -/
def showBuf (h : Heap) (l : Nat) : String :=
  match h l with
  | some ⟨.int (.int 32), ds, data⟩ => reprVec (w := 32) ds data
  | _ => "no i32 buffer"

-- C = A · B = [[20, 30, 40], [44, 70, 96]]
#eval match (matmulSmall.denote refs).run heap0 with
  | .ok (_, h) => showBuf h 2
  | .error _   => "UB"

-- C starts at 1 everywhere: the product is added to it
#eval match (matmulSmall.denote refs).run
    (fun l => if l = 2 then some (buf2 2 3 fun _ _ => 1) else heap0 l) with
  | .ok (_, h) => showBuf h 2        -- expect [[21, 31, 41], [45, 71, 97]]
  | .error _   => "UB"

-- A has only 1 row, but the loop reads row 1: out of bounds
#eval match (matmulSmall.denote refs).run
    (fun l => if l = 0 then some (buf2 1 4 fun r c => 4 * r + c + 1) else heap0 l) with
  | .ok (_, h) => showBuf h 2
  | .error _   => "UB"               -- expect UB

end MLIRSem
