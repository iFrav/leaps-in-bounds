module

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9B
def tb (x i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight x i) 1) 1
def UN : Nat := Nat.sub (Nat.shiftLeft 1 4096) 1
def pset : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, w => Nat.add (Nat.mul (Nat.shiftLeft 1 (Nat.shiftLeft 1 n))
      (cond (Nat.beq w n) (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 n)) 1) (pset n w))) (pset n w)
structure Pl where
  c0 : Nat
  c1 : Nat
  c2 : Nat
  c3 : Nat
def addPl (q : Pl) (p : Nat) : Pl :=
  ⟨Nat.xor q.c0 p, Nat.xor q.c1 (Nat.land q.c0 p), Nat.xor q.c2 (Nat.land q.c1 (Nat.land q.c0 p)),
   Nat.xor q.c3 (Nat.land q.c2 (Nat.land q.c1 (Nat.land q.c0 p)))⟩
def cntL : List Nat → Nat → Pl → Pl
  | [], _, q => q
  | p :: ps, x, q => cntL ps (Nat.shiftRight x 1) (cond (tb x 0) (addPl q p) q)
def geS (U : Nat) (q : Pl) (k : Nat) : Nat :=
  cond (Nat.ble 16 k) 0 <|
  let g0 := cond (tb k 0) q.c0 U
  let g1 := cond (tb k 1) (Nat.land q.c1 g0) (Nat.lor q.c1 g0)
  let g2 := cond (tb k 2) (Nat.land q.c2 g1) (Nat.lor q.c2 g1)
  cond (tb k 3) (Nat.land q.c3 g2) (Nat.lor q.c3 g2)
def leS (U : Nat) (q : Pl) (k : Nat) : Nat := Nat.xor U (geS U q (Nat.add k 1))
def eqS (U : Nat) (q : Pl) (k : Nat) : Nat := Nat.land (geS U q k) (leS U q k)
def lgStep (b : Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => lgStep b k (cond (Nat.beq (Nat.shiftRight b (Nat.add x (Nat.shiftLeft 1 k))) 0) x (Nat.add x (Nat.shiftLeft 1 k)))
def lg (b : Nat) : Nat := lgStep b 12 0
def anyL (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, C => cond (Nat.beq C 0) false (let y := lg C; f y || anyL f n (Nat.mod C (Nat.shiftLeft 1 y)))
def getN : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, n + 1 => getN as n
def getP : List Pl → Nat → Pl
  | [], _ => ⟨0, 0, 0, 0⟩
  | a :: _, 0 => a
  | _ :: as, n + 1 => getP as n
structure Cst where
  U : Nat
  Ps : List Nat
  Ws : List Nat
  pct : Nat
def pc9f (x : Nat) : Nat := (List.range 9).foldl (fun s i => Nat.add s (Nat.land (Nat.shiftRight x i) 1)) 0
def PSc : List Nat := (List.range 12).map (pset 12)
def CFc : Pl := cntL PSc 4095 ⟨0, 0, 0, 0⟩
def WSc : List Nat := (List.range 13).map (eqS UN CFc)
def PCTc : Nat := (List.range 512).foldl (fun s x => Nat.add s (Nat.mul (pc9f x) (Nat.shiftLeft 1 (Nat.mul 4 x)))) 0
def mkCst : Cst := ⟨UN, PSc, WSc, PCTc⟩
def pc9 (C : Cst) (x : Nat) : Nat := Nat.land (Nat.shiftRight C.pct (Nat.mul 4 x)) 15
def candS (C : Cst) (c : Nat) (Kr : List Nat) (Xs : List Nat) (Qs : List Pl) (cnt : List Nat) : Nat :=
  let s1 := (List.zip Qs Kr).foldl (fun s qk => Nat.land s (eqS C.U qk.1 qk.2)) (getN C.Ws c)
  (List.range 12).foldl (fun s w =>
    let s := cond (Nat.ble 4 (getN cnt w)) (Nat.land s (Nat.xor C.U (getN C.Ps w))) s
    cond (!(Nat.beq w 0) && Xs.all (fun x => Bool.beq (tb x (Nat.sub w 1)) (tb x w)))
      (Nat.land s (Nat.xor C.U (Nat.land (getN C.Ps w) (Nat.xor C.U (getN C.Ps (Nat.sub w 1)))))) s) s1
def domS (C : Cst) (cms ams : List Nat) (Xs : List Nat) (Qs : List Pl) (w : Nat) : Nat :=
  let cw := getN cms w
  let s := Nat.land (getN C.Ws 5) (Nat.xor C.U (getN C.Ps w))
  let s := (List.range 12).foldl (fun s v =>
    cond (!(Nat.beq v w) && Nat.ble 4 (pc9 C (Nat.land cw (getN cms v)))) (Nat.land s (Nat.xor C.U (getN C.Ps v))) s) s
  (List.zip (List.zip Xs Qs) ams).foldl (fun s e =>
    let cap := Nat.sub (cond (tb e.1.1 w) 3 4) (pc9 C (Nat.land e.2 cw))
    Nat.land s (leS C.U e.1.2 cap)) s
def suppS (C : Cst) (cms : List Nat) (doms : List Nat) (w Y : Nat) : Bool :=
  let qY := cntL C.Ps Y ⟨0, 0, 0, 0⟩
  let cw := getN cms w
  (List.range 12).all fun v => Nat.beq v w ||
    (let m := Nat.add (pc9 C (Nat.land cw (getN cms v))) (cond (tb Y v) 1 0)
     Nat.ble m 4 && !(Nat.beq (Nat.land (Nat.land (getN doms v) (cond (tb Y v) (getN C.Ps w) (Nat.xor C.U (getN C.Ps w))))
       (leS C.U qY (Nat.sub 4 m))) 0))
def colm (Xs : List Nat) (w : Nat) : Nat := (List.range 9).foldl (fun s i => Nat.add s (Nat.mul (cond (tb (getN Xs i) w) 1 0) (Nat.shiftLeft 1 i))) 0
def starsS (C : Cst) (ams : List Nat) (Xs : List Nat) (Qs : List Pl) : Bool :=
  let cms := (List.range 12).map (colm Xs)
  let doms := (List.range 12).map (domS C cms ams Xs Qs)
  ((List.range 12).all fun w => !(Nat.beq (getN doms w) 0)) &&
    (List.range 12).all fun w => anyL (suppS C cms doms w) 4096 (getN doms w)
def rs (C : Cst) (cs : List Nat) (Kt : List (List Nat)) (ams : List Nat) : Nat → Nat → List Nat → List Pl → List Nat → Bool
  | 0, _, Xs, Qs, _ => starsS C ams Xs Qs
  | t + 1, i, Xs, Qs, cnt => anyL (fun m => rs C cs Kt ams t (i + 1) (Xs ++ [m]) (Qs ++ [cntL C.Ps m ⟨0, 0, 0, 0⟩])
      ((List.range 12).map fun w => Nat.add (getN cnt w) (cond (tb m w) 1 0))) 4096
    (candS C (getN cs i) ((Kt.getD i []).take i) Xs Qs cnt)
end LeapsInBounds.Proofs.BookRamsey4722.No9B
