module

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No7D

def pc : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x &&& 1) + pc n (x >>> 1)

def pc14 (x : Nat) : Nat := pc 14 x

def bit (x i : Nat) : Bool := ((x >>> i) &&& 1) == 1

def setRow (g : List Nat) (a m : Nat) : List Nat := g.set a (g.getD a 0 ||| m)

def addEdge (g : List Nat) (a b : Nat) : List Nat := setRow (setRow g a (1 <<< b)) b (1 <<< a)

def addStar (g : List Nat) (a S : Nat) : List Nat :=
  (List.range 14).foldl (fun g v => if bit S v then addEdge g a v else g) g

def LM : Nat := 0x3F00

def base : List Nat :=
  let g := addEdge (List.replicate 14 0) 0 1
  let g := addStar g 0 0b11100
  let g := addStar g 1 0b11100
  let g := addStar g 5 0b11100
  let g := addStar g 6 0b11100
  let g := addStar g 7 0b11100
  let g := addStar g 2 (0b11 <<< 8)
  let g := addStar g 3 (0b11 <<< 10)
  addStar g 4 (0b11 <<< 12)

def grp (l : Nat) : Nat := (l - 8) / 2

def addL (g : List Nat) (μ : List Nat) : List Nat :=
  (List.range 14).foldl (fun g a => (List.range 14).foldl (fun g b =>
    if decide (8 ≤ a) && decide (a < b) && !(Nat.beq (grp a) (grp b)) && !(μ.contains ((1 <<< a) ||| (1 <<< b)))
    then addEdge g a b else g) g) g

def cuts : List Nat :=
  ((List.range 14).filter (fun a => decide (9 ≤ a))).flatMap fun a =>
    ((List.range 14).filter (fun b => decide (a < b))).map fun b => (1 <<< 8) ||| (1 <<< a) ||| (1 <<< b)

def pms (ok : Nat → Nat → Bool) : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _ + 1, [] => [[]]
  | f + 1, v :: rest => rest.flatMap fun u =>
      if ok v u then (pms ok f (rest.erase u)).map fun m => ((1 <<< v) ||| (1 <<< u)) :: m else []

def Ls : List Nat := [8, 9, 10, 11, 12, 13]

def cross (a b : Nat) : Bool := !(Nat.beq (grp a) (grp b))

def graphs1 : List (List Nat) :=
  (pms (fun _ _ => true) 6 Ls).flatMap fun π =>
  (pms cross 6 Ls).flatMap fun μ =>
  cuts.map fun A =>
    let g := addStar base 0 A
    let g := addStar g 1 (LM ^^^ A)
    let g := addStar g 5 (LM ^^^ π.getD 0 0)
    let g := addStar g 6 (LM ^^^ π.getD 1 0)
    let g := addStar g 7 (LM ^^^ π.getD 2 0)
    addL g μ

def omits : List Nat := [(1 <<< 8) ||| (1 <<< 9), (1 <<< 8) ||| (1 <<< 10)]

def graphs2 : List (List Nat × Nat) :=
  omits.flatMap fun O =>
  (pms cross 6 (Ls.filter fun l => !bit O l)).flatMap fun μ =>
  (List.range 10).flatMap fun s => ((List.range 10).filter fun t => decide (s ≤ t)).map fun t =>
    let A1 := cuts.getD s 0
    let A2 := cuts.getD t 0
    let g := addStar base 0 A1
    let g := addStar g 1 (LM ^^^ A1)
    let g := addEdge g 5 6
    let g := addStar g 5 A2
    let g := addStar g 6 (LM ^^^ A2)
    let g := addStar g 7 (LM ^^^ O)
    (addL g μ, O)

def iW1 : Nat := 0b11100000

def iW2 (O : Nat) : Nat := (1 <<< 7) ||| O

def TG : List (List Nat × Nat) :=
  graphs1.map (fun g => (g, iW1 ||| 0b11100)) ++ graphs2.map fun p => (p.1, iW2 p.2 ||| 0b11100)

def mk6 (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat + 32 * b5.toNat

def cnt6 (m : Nat) : Nat :=
  (bit m 0).toNat + (bit m 1).toNat + (bit m 2).toNat + (bit m 3).toNat + (bit m 4).toNat + (bit m 5).toNat

def int6 (a b : Nat) : Nat :=
  (bit a 0 && bit b 0).toNat + (bit a 1 && bit b 1).toNat + (bit a 2 && bit b 2).toNat +
    (bit a 3 && bit b 3).toNat + (bit a 4 && bit b 4).toNat + (bit a 5 && bit b 5).toNat

structure Code where
  a2 : Bool
  ax : Nat
  ay : Nat
  a5 : Nat
  a6 : Nat
  a7 : Nat
  iL : Nat
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  e4 : Nat
  e5 : Nat
deriving DecidableEq

structure LL where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  e3 : Nat
  e4 : Nat
  e5 : Nat

def eok (iL k e : Nat) : Bool := !bit e k && !bit e (k ^^^ 1) && cnt6 e == 3 + (bit iL k).toNat

def LLs (iL : Nat) : List LL :=
  ((List.range 64).filter fun e0 => eok iL 0 e0).flatMap fun e0 =>
  ((List.range 64).filter fun e1 => eok iL 1 e1 && bit e1 0 == bit e0 1).flatMap fun e1 =>
  ((List.range 64).filter fun e2 => eok iL 2 e2 && bit e2 0 == bit e0 2 && bit e2 1 == bit e1 2).flatMap fun e2 =>
  ((List.range 64).filter fun e3 => eok iL 3 e3 && bit e3 0 == bit e0 3 && bit e3 1 == bit e1 3 &&
    bit e3 2 == bit e2 3).flatMap fun e3 =>
  ((List.range 64).filter fun e4 => eok iL 4 e4 && bit e4 0 == bit e0 4 && bit e4 1 == bit e1 4 &&
    bit e4 2 == bit e2 4 && bit e4 3 == bit e3 4).flatMap fun e4 =>
  ((List.range 64).filter fun e5 => eok iL 5 e5 && bit e5 0 == bit e0 5 && bit e5 1 == bit e1 5 &&
    bit e5 2 == bit e2 5 && bit e5 3 == bit e3 5 && bit e5 4 == bit e4 5).map fun e5 =>
  ⟨e0, e1, e2, e3, e4, e5⟩

def c5ok (a2 : Bool) (a5 : Nat) : Bool :=
  if a2 then cnt6 a5 == 3 && bit a5 0 else cnt6 a5 == 4 && !bit a5 0

def c6ok (a2 : Bool) (a5 a6 : Nat) : Bool :=
  if a2 then cnt6 a6 == 3 && int6 a5 a6 == 0
  else cnt6 a6 == 4 && int6 a5 a6 == 2 && !bit a6 (if bit a5 1 then 1 else 2)

def c7ok (a2 : Bool) (a5 a6 a7 : Nat) : Bool :=
  if a2 then cnt6 a7 == 4 && !bit a7 0 && (!bit a7 1 || !bit a7 2)
  else cnt6 a7 == 4 && int6 a5 a7 == 2 && int6 a6 a7 == 2

def c4k (ax ay a5 a6 a7 iL k : Nat) : Bool :=
  (bit ax k).toNat + (bit ay k).toNat + (bit a5 k).toNat + (bit a6 k).toNat + (bit a7 k).toNat + (bit iL k).toNat == 3

def c4ok (ax ay a5 a6 a7 iL : Nat) : Bool :=
  c4k ax ay a5 a6 a7 iL 0 && c4k ax ay a5 a6 a7 iL 1 && c4k ax ay a5 a6 a7 iL 2 && c4k ax ay a5 a6 a7 iL 3 &&
    c4k ax ay a5 a6 a7 iL 4 && c4k ax ay a5 a6 a7 iL 5

def TGn : List Code :=
  [false, true].flatMap fun a2 =>
  ((List.range 64).filter fun ax => cnt6 ax == 3 && bit ax 0).flatMap fun ax =>
  ((List.range 64).filter fun ay => cnt6 ay == 3 && int6 ax ay == 0).flatMap fun ay =>
  ((List.range 64).filter fun a5 => c5ok a2 a5).flatMap fun a5 =>
  ((List.range 64).filter fun a6 => c6ok a2 a5 a6).flatMap fun a6 =>
  ((List.range 64).filter fun a7 => c7ok a2 a5 a6 a7).flatMap fun a7 =>
  ((List.range 64).filter fun iL => c4ok ax ay a5 a6 a7 iL).flatMap fun iL =>
  (LLs iL).map fun e => ⟨a2, ax, ay, a5, a6, a7, iL, e.e0, e.e1, e.e2, e.e3, e.e4, e.e5⟩

def baseRow (a2 : Bool) (w : Nat) : Nat :=
  if w = 0 then 30 else if w = 1 then 29 else if w < 5 then 227
  else if w = 5 then (if a2 then 92 else 28) else if w = 6 then (if a2 then 60 else 28) else 28

def crow (c : Code) (w : Nat) : Nat :=
  if w = 0 then c.ax else if w = 1 then c.ay else if w = 5 then c.a5 else if w = 6 then c.a6 else c.a7

def lrow (c : Code) (k : Nat) : Nat :=
  if k = 0 then c.e0 else if k = 1 then c.e1 else if k = 2 then c.e2 else if k = 3 then c.e3
  else if k = 4 then c.e4 else c.e5

def Phi (c : Code) (w v : Nat) : Bool :=
  if w < 8 then
    if v < 8 then bit (baseRow c.a2 w) v
    else if 2 ≤ w ∧ w < 5 then (v - 8) / 2 + 2 == w
    else bit (crow c w) (v - 8)
  else if v < 8 then
    if 2 ≤ v ∧ v < 5 then (w - 8) / 2 + 2 == v
    else bit (crow c v) (w - 8)
  else bit (lrow c (w - 8)) (v - 8)

def Psi (c : Code) (w : Nat) : Bool :=
  if w < 8 then bit (if c.a2 then 156 else 252) w else bit c.iL (w - 8)

def TGn2 : List Code := TGn.filter fun c => c.a2

end LeapsInBounds.Proofs.BookRamsey4722.No7D
