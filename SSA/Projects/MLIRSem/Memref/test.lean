/-
Tests for the `memref` dialect's denotation (`Memref.Op.denote`).

There is no parser for memref types yet, so these tests call `Op.denote`
directly on a hand-built heap, rather than parsing MLIR.

Values print in hexadecimal: `0x0000000c#32` is 12.
-/
import SSA.Projects.MLIRSem.Memref.Dialect
import SSA.Projects.MLIRSem.Arith.Semantics

namespace Memref
open Builtin LeanMLIR

/-! ## Setup -/

abbrev i32 : Scalar := .int (.int 32)
abbrev i64 : Scalar := .int (.int 64)

/-- `memref<2x3xi32>` -/
def t23 : MemrefScalar := ⟨[some 2, some 3], i32⟩

/-- `memref<4xi32>` -/
def t4 : MemrefScalar := ⟨[some 4], i32⟩

/-- `memref<2x3xi64>`: same shape as `t23`, different element type. -/
def t23i64 : MemrefScalar := ⟨[some 2, some 3], i64⟩

/-- Location 0: a 2×3 buffer with element `[i, j] = 10·i + j`.
    Location 1: a 1-D buffer `[100, 101, 102, 103]`.
    Every other location is empty. -/
def heap0 : Heap := fun r =>
  if r = 0 then
    some ⟨i32, [2, 3], fun i j => PoisonOr.value (BitVec.ofNat 32 (10 * i.val + j.val))⟩
  else if r = 1 then
    some ⟨i32, [4], fun i => PoisonOr.value (BitVec.ofNat 32 (100 + i.val))⟩
  else none

/-- An `index` operand. -/
def index_val (n : Nat) : TyDenote.toType indexTy := PoisonOr.value (BitVec.ofNat 64 n)

/-- A poison `index` operand. -/
def index_valPoison : TyDenote.toType indexTy := PoisonOr.poison

/-- An `i32` value to store. -/
def i32_val (n : Nat) : TyDenote.toType (Ty.shaped .scalar i32) := PoisonOr.value (BitVec.ofNat 32 n)

/-! ## Running and printing

`memref.load` and `memref.store`, as `MemM` computations. -/

def load (t : MemrefScalar) (loc : Nat) (ind : HVector toType t.IndexList) :
    MemM (TyDenote.toType (Ty.shaped .scalar t.data)) :=
  show MemM _ from do
    let r ← Op.denote (.load t) (.cons loc ind)
    pure r.head

def store (t : MemrefScalar) (v : TyDenote.toType (Ty.shaped .scalar t.data)) (loc : Nat)
    (ind : HVector toType t.IndexList) : MemM Unit :=
  show MemM _ from do
    let _ ← Op.denote (.store t) (.cons v (.cons loc ind))
    pure ()

/-- Run a computation that returns an `i32` from `heap0`, and print the
    result, or `UB`. -/
def run32 (prog : MemM (TyDenote.toType (Ty.shaped .scalar i32))) : String :=
  match prog.run heap0 with
  | .ok (x, _) => toString (show PoisonOr (BitVec 32) from x)
  | .error _   => "UB"

/-- Run a computation from `heap0` and only report whether it hit UB. -/
def runOk (prog : MemM α) : String :=
  match prog.run heap0 with
  | .ok _    => "ok"
  | .error _ => "UB"

/-! ## Loads -/

#eval run32 (load t23 0 [index_val 1, index_val 2]ₕ)        -- expect value 12 = 0x0c  (10·1 + 2)
#eval run32 (load t23 0 [index_val 0, index_val 0]ₕ)        -- expect value 0
#eval run32 (load t4  1 [index_val 3]ₕ)              -- expect value 103 = 0x67
#eval run32 (load t23 0 [index_val 2, index_val 0]ₕ)        -- expect UB: row 2 is out of bounds
#eval run32 (load t23 0 [index_val 1, index_val 3]ₕ)        -- expect UB: column 3 is out of bounds
#eval run32 (load t23 0 [index_valPoison, index_val 0]ₕ)    -- expect UB: poison index
#eval run32 (load t23 7 [index_val 0, index_val 0]ₕ)        -- expect UB: no buffer at location 7
#eval run32 (load t4  0 [index_val 0]ₕ)              -- expect UB: buffer 0 is 2-D, one index given
#eval runOk (load t23i64 0 [index_val 0, index_val 0]ₕ)     -- expect UB: buffer 0 holds i32, not i64

/-! ## Stores -/

-- store, then load the same element: the stored value
#eval run32 (do store t23 (i32_val 42) 0 [index_val 1, index_val 2]ₕ; load t23 0 [index_val 1, index_val 2]ₕ)   -- expect value 42 = 0x2a

-- store, then load a different element of the same buffer: unchanged
#eval run32 (do store t23 (i32_val 42) 0 [index_val 1, index_val 2]ₕ; load t23 0 [index_val 1, index_val 1]ₕ)   -- expect value 11 = 0x0b

-- store to buffer 0, then load from buffer 1: unchanged (no aliasing)
#eval run32 (do store t23 (i32_val 42) 0 [index_val 0, index_val 0]ₕ; load t4 1 [index_val 0]ₕ)          -- expect value 100 = 0x64

-- the second store wins
#eval run32 (do
  store t4 (i32_val 1) 1 [index_val 2]ₕ
  store t4 (i32_val 2) 1 [index_val 2]ₕ
  load t4 1 [index_val 2]ₕ)                                                             -- expect value 2

-- a read-modify-write, as in matmul: C[i][j] := C[i][j] + 5
#eval run32 (do
  let x ← load t23 0 [index_val 1, index_val 1]ₕ
  store t23 (Arith.addiPoison {} x (i32_val 5)) 0 [index_val 1, index_val 1]ₕ
  load t23 0 [index_val 1, index_val 1]ₕ)                                                      -- expect value 16 = 0x10

#eval runOk (store t23 (i32_val 42) 0 [index_val 2, index_val 0]ₕ)   -- expect UB: out of bounds
#eval runOk (store t23 (i32_val 42) 0 [index_valPoison, index_val 0]ₕ) -- expect UB: poison index
#eval runOk (store t23 (i32_val 42) 9 [index_val 0, index_val 0]ₕ)   -- expect UB: no buffer at location 9

-- UB stops the program: the load after a failing store never runs
#eval run32 (do store t23 (i32_val 42) 0 [index_val 5, index_val 5]ₕ; load t23 0 [index_val 0, index_val 0]ₕ)   -- expect UB

end Memref
