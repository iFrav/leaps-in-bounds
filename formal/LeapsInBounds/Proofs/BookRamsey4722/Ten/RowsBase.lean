module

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

def bit (x i : Nat) : Bool := Nat.beq ((x >>> i) &&& 1) 1

structure Pl where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat

def addPl (q : Pl) (P : Nat) : Pl :=
  ⟨q.c0 ^^^ P, q.c1 ^^^ (q.c0 &&& P), q.c2 ^^^ (q.c1 &&& (q.c0 &&& P)),
   q.c3 ^^^ (q.c2 &&& (q.c1 &&& (q.c0 &&& P)))⟩

def cntL : List Nat → Nat → Pl → Pl
  | [], _, q => q
  | P :: Ps, x, q => cntL Ps (x >>> 1) (bif bit x 0 then addPl q P else q)

def ge (U : Nat) (q : Pl) (k : Nat) : Nat :=
  bif Nat.ble 16 k then 0 else
  let g0 := bif bit k 0 then q.c0 else U
  let g1 := bif bit k 1 then q.c1 &&& g0 else q.c1 ||| g0
  let g2 := bif bit k 2 then q.c2 &&& g1 else q.c2 ||| g1
  bif bit k 3 then q.c3 &&& g2 else q.c3 ||| g2

def rng (U : Nat) (q : Pl) (lo hi : Nat) : Nat := ge U q lo &&& (U ^^^ ge U q (hi + 1))

def geP (L : Nat) (q : Pl) (m0 m1 m2 m3 : Nat) : Nat :=
  let g0 := (q.c0 &&& m0) ||| (L ^^^ m0)
  let g1 := (q.c1 &&& g0 &&& m1) ||| ((q.c1 ||| g0) &&& (L ^^^ m1))
  let g2 := (q.c2 &&& g1 &&& m2) ||| ((q.c2 ||| g1) &&& (L ^^^ m2))
  (q.c3 &&& g2 &&& m3) ||| ((q.c3 ||| g2) &&& (L ^^^ m3))

structure RM where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  h0 : Nat
  h1 : Nat
  h2 : Nat
  h3 : Nat
  B1 : Nat
  B0 : Nat

structure Dat where
  U : Nat
  FULL : Nat
  PS : List Nat
  PC : Pl
  OKF : Nat
  ADJ : Nat
  DEG : Nat
  KB : Nat
  RMIN : Nat
  CAP : Nat
  REP : Nat
  RMS : List RM
  ONESK : Nat
  GK : Nat
  POPT : Nat
  AUTS : List (List Nat)
  PAIRS : List (Nat × Nat)
  M1 : Nat
  M2 : Nat
  M4 : Nat
  M8 : Nat
  R16 : Nat
  hints : Bool
  SX : List (Nat × Nat)
  SN : List (Nat × Nat)

structure Res where
  ok : Bool
  n : Nat
  f : Nat
  hs : List Nat

def cnt (d : Dat) (x : Nat) : Pl := cntL d.PS x ⟨0, 0, 0, 0⟩
def popT (d : Dat) (v : Nat) : Nat := (d.POPT >>> (4 * v)) &&& 15

def rmAt : List RM → Nat → RM
  | [], _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | m :: _, 0 => m
  | _ :: ms, k + 1 => rmAt ms k

def lg (b : Nat) : Nat :=
  let step := fun (k x : Nat) => bif Nat.beq (b >>> (x + (1 <<< k))) 0 then x else x + (1 <<< k)
  step 0 (step 1 (step 2 (step 3 (step 4 (step 5 (step 6 (step 7 (step 8 (step 9 (step 10 0))))))))))

def spread : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => (x &&& 1) ||| (spread k (x >>> 1) <<< 10)

def spreadK : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, ones, x => (bif bit x 0 then ones else 0) ||| (spreadK k ones (x >>> 1) <<< 1025)

def setOrG : List Nat → Nat → Nat → Nat
  | [], _, a => a
  | P :: Ps, g, a => setOrG Ps (g >>> 1025) (bif bit g 0 then a ||| P else a)

def setAndG : List Nat → Nat → Nat → Nat
  | [], _, a => a
  | P :: Ps, g, a => setAndG Ps (g >>> 1025) (bif bit g 0 then a &&& P else a)

def tieBad (U : Nat) : List Nat → Nat → Nat → Nat → Nat
  | [], _, _, a => a
  | P :: Ps, prev, brk, a => tieBad U Ps P (brk >>> 1) (bif bit brk 0 then a else a ||| (P &&& (U ^^^ prev)))

def masksFor (d : Dat) (K r : Nat) : Option (Nat × Nat) :=
  let m := rmAt d.RMS r
  let g1 := ((K &&& m.B1) + d.ONESK) &&& d.GK
  let g0 := ((K &&& m.B0) + d.ONESK) &&& d.GK
  bif Nat.beq (g0 ||| g1) d.GK then some (d.GK ^^^ g1, d.GK ^^^ g0) else none

def candsOf (d : Dat) (Dp K brk r : Nat) : Option Nat :=
  match masksFor d K r with
  | none => none
  | some (m0, m1) =>
    some (((Dp >>> (2049 * r)) &&& d.U) &&& (d.U ^^^ setOrG d.PS (m0 >>> 1024) 0) &&&
      setAndG d.PS (m1 >>> 1024) d.U &&& (d.U ^^^ tieBad d.U d.PS 0 brk 0))

def pop2048 (d : Dat) (x : Nat) : Nat :=
  let x1 := x - ((x >>> 1) &&& d.M1)
  let x2 := (x1 &&& d.M2) + ((x1 >>> 2) &&& d.M2)
  let x3 := (x2 + (x2 >>> 4)) &&& d.M4
  let x4 := (x3 + (x3 >>> 8)) &&& d.M8
  ((x4 * d.R16) >>> (16 * 127)) &&& 65535

def ffLoop (d : Dat) (Dp K brk Pm : Nat) : Nat → Nat → Nat × Nat × Nat → Option (Nat × Nat)
  | 0, _, b => some (b.2.1, b.2.2)
  | k + 1, j, b =>
    bif bit Pm j then ffLoop d Dp K brk Pm k (j + 1) b else
    match candsOf d Dp K brk j with
    | none => none
    | some cs =>
      let c := pop2048 d cs
      ffLoop d Dp K brk Pm k (j + 1) (bif Nat.blt c b.1 then (c, j, cs) else b)

def autOk (d : Dat) (IN Pm : Nat) (sg : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (i, j) :: ps =>
    let si := sg.getD i 0
    let sj := sg.getD j 0
    bif !(bit Pm i && bit Pm j && bit Pm si && bit Pm sj) then true else
    let v := (IN >>> (4 * (10 * i + j))) &&& 15
    let a := bif Nat.blt si sj then si else sj
    let b := bif Nat.blt si sj then sj else si
    let w := (IN >>> (4 * (10 * a + b))) &&& 15
    bif Nat.blt w v then true else bif Nat.blt v w then false else autOk d IN Pm sg ps

def symOk (d : Dat) (IN Pm : Nat) : List (List Nat) → Bool
  | [] => true
  | sg :: gs => autOk d IN Pm sg d.PAIRS && symOk d IN Pm gs

def baseF (d : Dat) (t colw f : Nat) : Nat :=
  bif Nat.ble t f && Nat.ble (d.RMIN + t) f && Nat.ble (f - t) 10 && bit d.OKF (1024 * (f - 8) + colw)
  then rng d.U d.PC (f - t) (f - t) else 0

def rowCut (d : Dat) (t colw : Nat) : Nat → List Pl → List Pl → Nat → Nat
  | _, [], _, acc => acc
  | _, _ :: _, [], acc => acc
  | i, qx :: qxs, qc :: qcs, acc =>
    bif Nat.beq acc 0 then 0 else
    let a := (d.ADJ >>> (10 * i)) &&& 1023
    let di := (d.DEG >>> (4 * i)) &&& 15
    let p := popT d (colw &&& a)
    let r := bif bit colw i then (bif Nat.ble p 3 then rng d.U qx 0 (3 - p) else 0)
             else ge d.U qc (d.KB + p - di - t)
    rowCut d t colw (i + 1) qxs qcs (acc &&& r)

def wLoop (d : Dat) (C : Nat) (qxs qcs : List Pl) : Nat → List Nat → Bool
  | _, [] => false
  | w, P :: Ps =>
    let colw := (C >>> (10 * w)) &&& 1023
    let t := popT d colw
    let b := (baseF d t colw 8 ||| baseF d t colw 9 ||| baseF d t colw 10) &&& (d.U ^^^ P)
    bif Nat.beq (rowCut d t colw 0 qxs qcs b) 0 then true else wLoop d C qxs qcs (w + 1) Ps

def rowsOf : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, XP => (XP &&& 2047) :: rowsOf k (XP >>> 11)

def getL : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, n + 1 => getL as n

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
