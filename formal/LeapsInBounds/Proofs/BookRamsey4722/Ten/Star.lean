module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsBase
public import LeapsInBounds.Proofs.BookRamsey4722.No9Bits

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

local macro_rules | `($x &&& $y) => `(Nat.land $x $y)
local macro_rules | `($x ||| $y) => `(Nat.lor $x $y)
local macro_rules | `($x ^^^ $y) => `(Nat.xor $x $y)
local macro_rules | `($x <<< $y) => `(Nat.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(Nat.shiftRight $x $y)
local macro_rules | `($x + $y) => `(Nat.add $x $y)
local macro_rules | `($x - $y) => `(Nat.sub $x $y)
local macro_rules | `($x * $y) => `(Nat.mul $x $y)

def setL (l : List Nat) (w v : Nat) : List Nat := (List.range 11).map fun u => bif Nat.beq u w then v else getL l u

def supV (d : Dat) (Ds cols : List Nat) (w Y : Nat) (qY qYc : Pl) (v : Nat) : Bool :=
  Nat.beq v w ||
    (let cw := getL cols w
     let cv := getL cols v
     let m := popT d (cw &&& cv)
     let Dv := getL Ds v
     let Pw := getL d.PS w
     let S := bif bit Y v then (bif Nat.ble m 3 then Dv &&& Pw &&& rng d.U qY 0 (3 - m) else 0)
       else Dv &&& (d.U ^^^ Pw) &&& ge d.U qYc ((14 + m) - (popT d cw + popT d cv + popT d Y))
     !Nat.beq S 0)

def supp (d : Dat) (Ds cols : List Nat) (w Y : Nat) : Bool :=
  (List.range 11).all (supV d Ds cols w Y (cnt d Y) (cnt d (d.FULL ^^^ Y)))

def selL (f : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, a => a
  | n + 1, C, a => bif Nat.beq C 0 then a else
    let y := No9B.lg C
    selL f n (Nat.mod C (1 <<< y)) (bif f y then a ||| (1 <<< y) else a)

def sweepY (d : Dat) (Ds cols : List Nat) : List Nat :=
  (List.range 11).map fun w => selL (supp d Ds cols w) 2048 (getL Ds w) 0

structure ZQ where
  z : Nat
  pz : Nat
  q : Pl
  qc : Pl

def parV (d : Dat) (cols : List Nat) (v : Nat) : List (Nat × Nat) :=
  let cv := getL cols v
  cols.map fun cw => (popT d (cw &&& cv), popT d cw + popT d cv)

def supZ (d : Dat) (Pv : Nat) (Z : ZQ) : Nat → List (Nat × Nat) → List Nat → List Nat
  | _, [], _ => []
  | _, _ :: _, [] => []
  | w, p :: ps, a :: as =>
    (a ||| (bif bit Z.z w then (bif Nat.ble p.1 3 then Pv &&& rng d.U Z.q 0 (3 - p.1) else 0)
      else (d.U ^^^ Pv) &&& ge d.U Z.qc ((14 + p.1) - (p.2 + Z.pz)))) :: supZ d Pv Z (w + 1) ps as

def supAll (d : Dat) (Pv Dv : Nat) (ps : List (Nat × Nat)) : List ZQ → List Nat → List Nat
  | [], a => a
  | Z :: zs, a => supAll d Pv Dv ps zs (bif bit Dv Z.z then supZ d Pv Z 0 ps a else a)

def andL : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a &&& b) :: andL as bs
  | _, _ => []

def sweepV (d : Dat) (Ds0 cols : List Nat) (chg : Nat) : Nat → List (List ZQ) → List Nat → List Nat
  | _, [], Ds => Ds
  | v, zs :: zss, Ds => bif !bit chg v then sweepV d Ds0 cols chg (v + 1) zss Ds else
    let sv := supAll d (getL d.PS v) (getL Ds0 v) (parV d cols v) zs (List.replicate 11 0)
    sweepV d Ds0 cols chg (v + 1) zss (andL Ds (setL sv v d.U))

def sweep (d : Dat) (zss : List (List ZQ)) (Ds cols : List Nat) (chg : Nat) : List Nat := sweepV d Ds cols chg 0 zss Ds

def allL (f : Nat → Bool) : Nat → Nat → Bool
  | 0, C => Nat.beq C 0
  | n + 1, C => bif Nat.beq C 0 then true else
    let y := No9B.lg C
    f y && allL f n (Nat.mod C (1 <<< y))

def chgOf (Ds Ds' : List Nat) : Nat :=
  (List.range 11).foldl (fun a w => bif Nat.beq (getL Ds' w) (getL Ds w) then a else a ||| (1 <<< w)) 0

def minW (d : Dat) (Ds : List Nat) : Nat :=
  ((List.range 11).foldl (fun (b : Nat × Nat) w =>
    let p := pop2048 d (getL Ds w)
    bif Nat.blt p b.1 then (p, w) else b) (4096, 0)).2

def closeF (d : Dat) (zss : List (List ZQ)) (cols : List Nat) : Nat → List Nat → Nat → Bool
  | 0, _, _ => false
  | n + 1, Ds, chg => bif (List.range 11).any (fun w => Nat.beq (getL Ds w) 0) then true else
    let Ds' := bif Nat.beq chg 2047 then sweepY d Ds cols else sweep d zss Ds cols chg
    let chg' := chgOf Ds Ds'
    bif !Nat.beq chg' 0 then closeF d zss cols n Ds' chg' else
    let w := minW d Ds
    allL (fun y => closeF d zss cols n (setL Ds w (1 <<< y)) (1 <<< w)) 2048 (getL Ds w)

def zqs (d : Dat) : Nat → Nat → List ZQ
  | 0, _ => []
  | n + 1, C => bif Nat.beq C 0 then [] else
    let z := No9B.lg C
    ⟨z, popT d z, cnt d z, cnt d (d.FULL ^^^ z)⟩ :: zqs d n (Nat.mod C (1 <<< z))

def d0of (d : Dat) (C : Nat) (qxs qcs : List Pl) (w : Nat) : Nat :=
  let colw := (C >>> (10 * w)) &&& 1023
  let t := popT d colw
  rowCut d t colw 0 qxs qcs
    ((baseF d t colw 8 ||| baseF d t colw 9 ||| baseF d t colw 10) &&& (d.U ^^^ getL d.PS w))

def starX (d : Dat) (C : Nat) (qxs qcs : List Pl) : Bool :=
  let D0 := (List.range 11).map (d0of d C qxs qcs)
  closeF d (D0.map (zqs d 2048)) ((List.range 11).map fun w => (C >>> (10 * w)) &&& 1023) 400 D0 2047

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
