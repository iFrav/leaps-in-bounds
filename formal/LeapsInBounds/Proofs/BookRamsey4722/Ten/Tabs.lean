module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

@[expose] public section

local macro_rules | `($x &&& $y) => `(Nat.land $x $y)
local macro_rules | `($x ||| $y) => `(Nat.lor $x $y)
local macro_rules | `($x ^^^ $y) => `(Nat.xor $x $y)
local macro_rules | `($x <<< $y) => `(Nat.shiftLeft $x $y)
local macro_rules | `($x >>> $y) => `(Nat.shiftRight $x $y)
local macro_rules | `($x + $y) => `(Nat.add $x $y)
local macro_rules | `($x - $y) => `(Nat.sub $x $y)
local macro_rules | `($x * $y) => `(Nat.mul $x $y)
local macro_rules | `($x / $y) => `(Nat.div $x $y)

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
open Rows

def UM : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def pc (x : Nat) : Nat := (cPOPT >>> (4 * x)) &&& 15
def tri (n : Nat) : Nat := (n * (n - 1)) / 2

def UPT : List Nat := [0x1, 0x100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000100000000000000010000000100010117, 0x100000000000000000000000000000001000000000000000100000001000101170000000000000000000000000000000100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177f, 0x100000000000000010000000100010117000000000000000100000001000101170000000100010117000101170117177f000000000000000100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff, 0x100000001000101170000000100010117000101170117177f0000000100010117000101170117177f000101170117177f0117177f177f7fff0000000100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff, 0x100010117000101170117177f000101170117177f0117177f177f7fff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff000101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7fffffffffffffff, 0x101170117177f0117177f177f7fff0117177f177f7fff177f7fff7fffffff0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7fffffffffffffff0117177f177f7fff177f7fff7fffffff177f7fff7fffffff7fffffffffffffff177f7fff7fffffff7fffffffffffffff7fffffffffffffffffffffffffffffff, 0x117177f177f7fff177f7fff7fffffff177f7fff7fffffff7fffffffffffffff177f7fff7fffffff7fffffffffffffff7fffffffffffffffffffffffffffffff177f7fff7fffffff7fffffffffffffff7fffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x177f7fff7fffffff7fffffffffffffff7fffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff]
def upTo (k : Nat) : Nat := getL UPT k
def ge1024 (q : Pl) (k : Nat) : Nat := ge UM q k
def eq1024 (q : Pl) (k : Nat) : Nat := rng UM q k k

structure Rw where
  i : Nat
  a : Nat
  d : Nat
  c : Nat

def rowAt (rows : List Rw) (k : Nat) : Rw := rows.getD k ⟨0, 0, 0, 0⟩
def sum10 (f : Nat → Nat) : Nat := ((List.range 10).map f).sum
def all10 (p : Nat → Bool) : Bool := (List.range 10).all p

def rowsOK (rows : List Rw) (e : List Nat) : Bool :=
  all10 fun k => Nat.beq ((rowAt rows k).d + e.getD k 0) 10 &&
    Nat.beq ((rowAt rows k).c + 1 + pc (rowAt rows k).a) (rowAt rows k).d

def Bp (rows : List Rw) (a b : Nat) : Nat :=
  (bif bit (rowAt rows a).a b then 5 else ((rowAt rows a).d + (rowAt rows b).d) - 12) -
    pc ((rowAt rows a).a &&& (rowAt rows b).a)

def CJs (rows : List Rw) (J : Nat) : Nat := sum10 fun a => bif bit J a then (rowAt rows a).c else 0

def SOJs (rows : List Rw) (J : Nat) : Nat :=
  sum10 fun a => bif bit J a then (sum10 fun b => bif bit J b && !Nat.beq a b then Bp rows a b else 0) else 0

def plane (w : Nat → Nat) (q : Nat) : Nat :=
  (List.range 10).foldl (fun a b => bif (w b).testBit q then a ||| (1 <<< b) else a) 0

def wsum4 (w : Nat → Nat) (J : Nat) : Nat :=
  pc (plane w 0 &&& J) + 2 * pc (plane w 1 &&& J) + 4 * pc (plane w 2 &&& J) + 8 * pc (plane w 3 &&& J)

def bpw (rows : List Rw) (a b : Nat) : Nat := bif Nat.beq a b then 0 else Bp rows a b

def okW (rows : List Rw) : Bool :=
  all10 fun a => Nat.blt (rowAt rows a).c 16 && all10 fun b => Nat.blt (Bp rows a b) 16

def CJ (rows : List Rw) (J : Nat) : Nat :=
  bif okW rows then wsum4 (fun a => (rowAt rows a).c) J else CJs rows J

def SOJ (rows : List Rw) (J : Nat) : Nat :=
  bif okW rows then sum10 (fun a => bif bit J a then wsum4 (bpw rows a) J else 0) else SOJs rows J

def NPJ (J : Nat) : Nat := 3 * (pc J * (pc J - 1))

def jle (rows : List Rw) (J lhs rhs : Nat) : Bool :=
  let C := CJ rows J
  let k := C / 11
  Nat.ble (lhs + SOJ rows J + 11 * (k * (k + 1))) (rhs + 2 * (k * C) + NPJ J)

def lexIdx (i j : Nat) : Nat := 9 * i - (i * (i - 1)) / 2 + (j - i - 1)

def factEdge (rows : List Rw) (fact i j : Nat) : Bool :=
  !Nat.beq fact 0 && bit (rowAt rows i).a j && (Nat.beq (rowAt rows i).d 10 || Nat.beq (rowAt rows j).d 10)
def pairOK (rows : List Rw) (fact LO HI i j J : Nat) : Bool :=
  let lo := tab4 LO i j
  let hi := tab4 HI i j
  let ci := (rowAt rows i).c
  let cj := (rowAt rows j).c
  let b3 := Bp rows i j
  let fe := factEdge rows fact i j
  let loOK := Nat.beq lo 0 || Nat.ble (lo + 11) (ci + cj) ||
    (!Nat.beq J 0 && bit J i && bit J j && Nat.blt J 1024 && jle rows J (2 * (lo + 3)) (2 * b3)) ||
    (fe && ((Nat.beq fact 1 && Nat.ble (lo + 4) b3) || (Nat.beq fact 2 && Nat.ble (lo + 3) b3) ||
      (Nat.beq fact 3 && Nat.ble lo 2)))
  let hiOK := Nat.ble b3 (hi + 3) || Nat.ble ci hi || Nat.ble cj hi
  loOK && hiOK && Nat.beq (tab4 LO j i) lo && Nat.beq (tab4 HI j i) hi && Nat.ble hi 14
def pairsOK (rows : List Rw) (fact LO HI : Nat) (low : List Nat) : Bool :=
  all10 fun i => all10 fun j => !Nat.blt i j || pairOK rows fact LO HI i j (low.getD (lexIdx i j) 0)

def Tz2 (z k : Nat) : Nat := bif Nat.ble k z then (z - k) * (z - k - 1) else (k - z) * (k - z + 1)

def del4s (rows : List Rw) (J : Nat) : Nat :=
  let C := CJ rows J
  let k := C / 11
  let q := cntL (cPS10) J ⟨0, 0, 0, 0⟩
  let L := SOJ rows J + 11 * (k * (k + 1))
  let R := 2 * (k * C) + NPJ J
  bif Nat.blt (pc J) 2 || !Nat.blt J 1024 then 0 else
  (List.range 11).foldl (fun acc z => bif Nat.blt L (Tz2 z k + R) then acc ||| eq1024 q z else acc) 0

def badZ (L R k : Nat) : Nat :=
  (List.range 11).foldl (fun acc z => bif Nat.blt L (Tz2 z k + R) then acc ||| (1 <<< z) else acc) 0

def loZ (bz : Nat) : Nat := (List.range 11).foldr (fun z acc => bif bz.testBit z then acc else z) 11
def hiZ (bz : Nat) : Nat := (List.range 11).foldl (fun acc z => bif bz.testBit z then acc else z) 0

def d4bz (rows : List Rw) (J : Nat) : Nat :=
  badZ (SOJ rows J + 11 * (CJ rows J / 11 * (CJ rows J / 11 + 1))) (2 * (CJ rows J / 11 * CJ rows J) + NPJ J)
    (CJ rows J / 11)

def d4fast (rows : List Rw) (J : Nat) : Bool :=
  !(Nat.blt (pc J) 2 || !Nat.blt J 1024) && Nat.ble (loZ (d4bz rows J)) (hiZ (d4bz rows J)) &&
    Nat.beq (d4bz rows J) (2047 ^^^ ((2 ^ (hiZ (d4bz rows J) + 1) - 1) ^^^ (2 ^ loZ (d4bz rows J) - 1)))

def del4 (rows : List Rw) (J : Nat) : Nat :=
  bif d4fast rows J then UM &&& (UM ^^^ rng UM (cntL (cPS10) J ⟨0, 0, 0, 0⟩) (loZ (d4bz rows J)) (hiZ (d4bz rows J)))
  else del4s rows J

def delG (rows : List Rw) : Nat :=
  (List.range 10).foldl (fun acc i => bif Nat.beq (rowAt rows i).d 10 then
    acc ||| (getL cPS10 i &&& (UM ^^^ eq1024 (cntL cPS10 (rowAt rows i).a ⟨0, 0, 0, 0⟩) 1)) else acc) 0
def Gn (n t : Nat) : Nat :=
  bif Nat.beq n 0 then (bif Nat.beq t 0 then 0 else 1000000) else
  let k := t / n; k * t - (n * (k * (k + 1))) / 2

def capA (rows : List Rw) (m f i : Nat) : Nat := bif bit m i then 3 else ((rowAt rows i).d + f) - 14

def binOK (rows : List Rw) (fact : Nat) (m f kind J : Nat) : Bool :=
  let t := pc m
  let r := f - t
  bif !Nat.blt m 1024 then false else
  bif Nat.beq kind 3 then Nat.beq fact 3 && bit (delG rows) m else
  bif !(Nat.ble 4 r && Nat.ble r 10 && Nat.ble t f) then false else
  let neg := fun i => Nat.blt (capA rows m f i) (pc ((rowAt rows i).a &&& m)) && (bit m i || Nat.ble 14 ((rowAt rows i).d + f))
  bif Nat.beq kind 0 then Nat.blt J 10 && neg J else
  bif !(Nat.beq kind 2 && Nat.blt J 1024) then false else
  bif (List.range 10).any neg then true else
  let Ls := sum10 fun i => bif bit J i then Nat.min (capA rows m f i - pc ((rowAt rows i).a &&& m)) r else 0
  let C := CJ rows J
  let z := pc (m &&& J)
  let W := C - z
  let y := Nat.min ((r * W) / 10) Ls
  Nat.blt (SOJ rows J) (z * (z - 1) + 2 * Gn r y + 2 * Gn (10 - r) (W - y) + NPJ J)

def masksOK (rows : List Rw) (fact ok8 ok9 ok10 surv : Nat) (Js : List Nat) (bins : List (Nat × Nat × Nat × Nat)) : Bool :=
  let small := upTo 6
  let D4 := Js.foldl (fun a J => a ||| del4 rows J) 0
  let DG := bif Nat.beq fact 3 then delG rows else 0
  let gone := (UM ^^^ surv) &&& (D4 ||| DG)
  let binDel := fun f => bins.foldl (fun a b => bif Nat.beq b.2.1 f || Nat.beq b.2.2.1 3 then a ||| (1 <<< b.1) else a) 0
  let rangeF := fun f => small &&& upTo (f - 4)
  let needF := fun f ok => rangeF f &&& (UM ^^^ ok) &&& (UM ^^^ (gone ||| binDel f))
  Nat.beq (small &&& (UM ^^^ surv) &&& (UM ^^^ (D4 ||| DG))) 0 &&
  Nat.beq (needF 8 ok8) 0 && Nat.beq (needF 9 ok9) 0 && Nat.beq (needF 10 ok10) 0 &&
  bins.all fun b => binOK rows fact b.1 b.2.1 b.2.2.1 b.2.2.2

def wfOK (rows : List Rw) (e : List Nat) (fact : Nat) : Bool :=
  Nat.ble fact 3 &&
  all10 (fun i => Nat.blt (rowAt rows i).a 1024 && !bit (rowAt rows i).a i && Nat.ble (pc (rowAt rows i).a) 3 &&
    Nat.ble (e.getD i 0) 2 &&
    all10 (fun j => Nat.beq (bit (rowAt rows i).a j).toNat (bit (rowAt rows j).a i).toNat)) &&
  (!Nat.beq fact 3 || all10 (fun i => Nat.beq (pc (rowAt rows i).a) 3 && all10 (fun j =>
    Nat.beq i j ||
    (bif bit (rowAt rows i).a j then Nat.beq (pc ((rowAt rows i).a &&& (rowAt rows j).a)) 0
     else Nat.ble (pc ((rowAt rows i).a &&& (rowAt rows j).a)) 1))))

def tabOK (rows : List Rw) (e : List Nat) (fact LO HI ok8 ok9 ok10 surv : Nat) (Js : List Nat)
    (bins : List (Nat × Nat × Nat × Nat)) (low : List Nat) : Bool :=
  wfOK rows e fact && rowsOK rows e && pairsOK rows fact LO HI low && masksOK rows fact ok8 ok9 ok10 surv Js bins &&
    Nat.blt (ok8 ||| ok9 ||| ok10) (2 ^ 1024)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
