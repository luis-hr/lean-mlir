import SSA.Projects.MLIRSem.VectorD.Basic
import SSA.Projects.MLIRSem.Builtin.Semantics
import SSA.Projects.MLIRSem.Misc

open Builtin
-- For the sake of modularity, the definition of poison operations on bitvectors
-- is repeated here so that this dialect does not depend on Arith.


def addPoison (x : IntW n) (y : IntW n) := do
  let x' ← x
  let y' ← y
  .value (x' + y')

def mulPoison (x : IntW n) (y : IntW n) := do
  let x' ← x
  let y' ← y
  .value (x' * y')

def reduceAddPoison (x : Fin n -> IntW m)
  (init : IntW m := .value (0#m)) :
  IntW m :=
  Fin.foldl n (fun acc i => addPoison (x i) acc ) init

def reduceMulPoison (x : Fin n -> IntW m)
  (init : IntW m := .value (1#m)) :
  IntW m :=
  Fin.foldl n (fun acc i => mulPoison (x i) acc ) init

def extractPoison (v : Fin n → IntW w) : IntW index_def → IntW w
  | .value i => if h : i.toNat < n then v ⟨i.toNat, h⟩ else .poison
  | .poison  => .poison

def extractVec (v : Fin n → α) : IntW index_def → Option α
  | .value i => if h : i.toNat < n then v ⟨i.toNat, h⟩ else none
  | .poison  => none

def compute_dyn_ind : List (Option α) → List Ty
  | [] => []
  | .none :: t => indexTy :: compute_dyn_ind t
  | .some _ :: t => compute_dyn_ind t

/-- The dynamic position operands, as a plain list (they're all `index`). -/
def dynOperands : (pos : List (Option α)) → HVector toType (compute_dyn_ind pos) → List (IntW index_def)
  | [],           .nil       => []
  | .none :: t,   .cons x xs => (x : IntW index_def) :: dynOperands t xs
  | .some _ :: t, xs         => dynOperands t xs

/-- A position as a `Nat`: poison or negative (including -1) gives `none`. -/
def toPos : IntW 64 → Option Nat
  | .value b => if b.toInt < 0 then none else some b.toNat
  | .poison  => none

/-- A vector (or scalar) of poison, for a failed extract. -/
def poisonVec : (ds : List Nat) → denoteVec ds (PoisonOr α)
  | []      => .poison
  | _ :: tl => fun _ => poisonVec tl

def extractVecPoison (dims : List Nat) (s_pos : List (Option (BitVec 64)))
    (dyn : List (IntW 64)) (v : denoteVec dims (PoisonOr α)) :
    denoteVec (dims.drop s_pos.length) (PoisonOr α) :=
  let pos_filled_In : Option (List Nat) := do
    let all ← Misc.fillIn (s_pos.map (·.map PoisonOr.value)) dyn
    all.mapM toPos
  match pos_filled_In with
  | none    => poisonVec _
  | some ps =>
    if h : ps.length = s_pos.length then
      h ▸ (extractVec dims ps v).getD (poisonVec _)
    else poisonVec _


def test_1 (i : Fin 10) : (IntW 10) := .value (i.val)

#eval reduceAddPoison test_1 (.value 10)

def test_2 (i : Fin 10) : IntW 10 := if i.val = 3 then .poison else .value (BitVec.ofNat 10 i.val)
#eval reduceAddPoison test_2          -- expect poison

def test_3 (_ : Fin 10) : IntW 10 := .value (BitVec.ofNat 10 1000)
#eval reduceAddPoison test_3          -- expect (value 0x310#10)

#eval reduceAddPoison test_1 (.value 5#10)   -- expect 50 → (value 0x032#10)
