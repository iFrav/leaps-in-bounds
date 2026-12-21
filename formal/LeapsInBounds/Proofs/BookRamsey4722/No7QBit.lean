module

public import LeapsInBounds.Proofs.BookRamsey4722.No7QGen

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No7D

def TRI : Nat := 0x7068646261585452514c4a49464543383432312c2a292625231c1a191615130e0d0b07

def SI : Nat := 0x800000000ff03c000001f87ff800000000f40000000178e2380000e3b8fc7000000071200000001b4992600016cdb336800000192100000001d254950001b56d4ad8000002a4080000001e12c4b0001da7685b80000034804000000187e200e00e03bf03f000001c010200000014b990098160cdccce8000064020100000012d5480541a156ab5580000a8040080000011e2c402c1c1a717a380000d008004000000cc7820832660e3cf1800030410002000000aab41042aaa155b6a80005082000100000099cc0821acc24e79c80006104000080000066cc041273243679b00009208000040000055b4020975482db6d0000a410000020000033780104f9901bcf60000c82000001000018801f8e00efc00e3f0007000010000800014402e6981773032ce801900002000040001220355541baa85555802a0000400002000111038b2c1dc5869a3803400008000010000c0831e83278f182f180c100010000008000a042ad42ab56a856a81420002000000400090227321ad39b099c8184000400000020006011b31272d9c919b02480008000000100050096d0974b6d216d0290001000000008003004de04f86f640f60320002000000004000c83207b386f1bc098c01004000000002000a4290b6b4b6ada12940200800000000100092248cdb2d9b6624980401000000000080061184ce6d39ce643240802000000000040050942b56b56d5a852810040000000000200304c178e78f63d0630200800000000001000d034d1ddc5f165844401000000000000800a82aaadbaaeaaa84880200000000000040064196757735cd30510040000000000002001c071f8efc3f1c0620080000

def ORD : Nat := 0xdcba9876510432
def POS : Nat := 0xdcba9876521043

def POP : Nat := 0xfb5d6cd6cb23d6cb23b238dad6cb23b238dab238da8da691d6cb23b238dab238da8da691b238da8da6918da691691448

def B1 : Nat := 0x44b12cb7
def FULL35 : Nat := 0x7ffffffff

def SEPF : Nat := 0x91227fbfd2d9feff4b4909b4d8

def ALW : Nat := 0x58010eb16f0023fe3f6005baedfc00fffff5c3b0eb16f8fe3fe3f76edbaedfffffffff

def bt (x i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight x i) 1) 1

def ln (P w i : Nat) : Nat := Nat.land (Nat.shiftRight P (Nat.mul w i)) (Nat.sub (Nat.shiftLeft 1 w) 1)

def hp (f : Nat → Nat) (B : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i => Nat.add (f i) (Nat.mul B (hp f B n (Nat.add i 1)))

def lnB (P B i : Nat) : Nat := Nat.mod (Nat.div P (Nat.pow B i)) B

def bitsN (f : Nat → Bool) (n : Nat) : Nat := hp (fun u => cond (f u) 1 0) 2 n 0

def tri (t : Nat) : Nat := ln TRI 8 t
def ordB (k : Nat) : Nat := ln ORD 4 k
def posB (w : Nat) : Nat := ln POS 4 w
def pop7 (x : Nat) : Nat := ln POP 3 x
def pop14 (x : Nat) : Nat := Nat.add (pop7 (Nat.land x 127)) (pop7 (Nat.shiftRight x 7))
def sset (t s : Nat) : Nat := cond (Nat.ble s 3) (ln SI 35 (Nat.add (Nat.mul 4 t) s)) 0

def force (x : Nat) (f : Nat → Bool) : Bool :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem force_eq (x : Nat) (f : Nat → Bool) : force x f = f x := by cases x <;> rfl

def upd (M : Nat → Nat) (w m : Nat) : Nat → Nat := fun v => cond (Nat.beq v w) m (M v)

def anyBit (x : Nat) (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => (bt x n && f n) || anyBit x f n

def anyN (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => f n || anyN f n

def allN (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f n && allN f n

def packG (c : Code) : Nat :=
  hp (fun w => cond (Nat.blt w 14) (bitsN (Phi c w) 14) (bitsN (Psi c) 14)) 16384 15 0

def rowG (G w : Nat) : Nat := lnB G 16384 w

def kv (cg : Nat) (adj : Bool) : Nat :=
  cond adj (cond (Nat.ble cg 3) (Nat.sub 3 cg) 4) (cond (Nat.ble cg 6) (Nat.sub 6 cg) 4)

def kB (G w v : Nat) : Nat := kv (pop14 (Nat.land (rowG G w) (rowG G v))) (bt (rowG G w) v)

def pg (w : Nat) : Nat :=
  cond (Nat.beq w 2) 1 (cond (Nat.beq w 3) 128 (cond (Nat.beq w 4) 0x40000000 FULL35))

def baseB (G w : Nat) : Nat := Nat.land (cond (bt (lnB G 16384 14) w) B1 (Nat.xor FULL35 B1)) (pg w)

def candR (G : Nat) (st : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => baseB G (ordB k)
  | j + 1 => Nat.land (candR G st k j) (sset (st j) (kB G (ordB k) (ordB j)))

def nextU (U t : Nat) : Nat := Nat.land U (Nat.xor 7 (ln SEPF 3 t))

def srchG (G : Nat) (leaf : (Nat → Nat) → Nat → Bool) : Nat → Nat → (Nat → Nat) → Nat → Bool
  | 0, _, st, U => leaf st U
  | n + 1, k, st, U => anyBit (Nat.land (candR G st k k) (ln ALW 35 U)) (fun t =>
      force (nextU U t) (srchG G leaf n (Nat.add k 1) (upd st k t))) 35

def okST (G : Nat) (M X : Nat → Nat) (i a : Nat) : Bool :=
  allN (fun w => Nat.ble (Nat.add (pop7 (Nat.land a (M w))) (pop14 (Nat.land (X i) (rowG G w))))
    (cond (bt (M w) i) 3 (Nat.add 3 (pop7 a)))) 14

def okSS (X A : Nat → Nat) (i a : Nat) : Bool :=
  allN (fun j => Nat.ble (Nat.add (Nat.add (pop14 (Nat.land (X i) (X j))) (pop7 (Nat.land a (A j)))) 1)
    (cond (bt a j) 3 (Nat.add (pop7 a) (pop7 (A j))))) i

def lowP (A : Nat → Nat) (i : Nat) : Nat := bitsN (fun j => Nat.blt j i && bt (A j) i) 7

def srchH (G : Nat) (M X : Nat → Nat) : Nat → Nat → (Nat → Nat) → Bool
  | 0, _, _ => true
  | n + 1, i, A => anyN (fun h => force (Nat.lor (lowP A i) (Nat.shiftLeft h (Nat.add i 1))) fun a =>
      (Nat.ble (pop7 a) 3 && okST G M X i a && okSS X A i a) && srchH G M X n (Nat.add i 1) (upd A i a))
      (Nat.shiftLeft 1 (Nat.sub 6 i))

def leafB (G : Nat) (st : Nat → Nat) : Bool :=
  allN (fun i => Nat.beq (pop14 (bitsN (fun w => bt (tri (st (posB w))) i) 14)) 6) 7 &&
    srchH G (fun w => tri (st (posB w))) (fun i => bitsN (fun w => bt (tri (st (posB w))) i) 14) 7 0 fun _ => 0

def forceC (c : Code) (f : Code → Bool) : Bool :=
  force c.ax fun ax => force c.ay fun ay => force c.a5 fun a5 => force c.a6 fun a6 => force c.a7 fun a7 =>
  force c.iL fun iL => force c.e0 fun e0 => force c.e1 fun e1 => force c.e2 fun e2 => force c.e3 fun e3 =>
  force c.e4 fun e4 => force c.e5 fun e5 =>
  cond c.a2 (f ⟨true, ax, ay, a5, a6, a7, iL, e0, e1, e2, e3, e4, e5⟩) (f ⟨false, ax, ay, a5, a6, a7, iL, e0, e1, e2, e3, e4, e5⟩)

def part7 (a2 : Bool) (ax ay a5 a6 a7 : Nat) : List Code :=
  ((List.range 64).filter fun iL => c4ok ax ay a5 a6 a7 iL).flatMap fun iL =>
  (LLs iL).map fun e => ⟨a2, ax, ay, a5, a6, a7, iL, e.e0, e.e1, e.e2, e.e3, e.e4, e.e5⟩

def leafQ (cs : List Code) (st : Nat → Nat) (U : Nat) : Bool :=
  cs.any fun c => forceC c fun c => force (packG c) fun G => srchG G (fun st _ => leafB G st) 6 8 st U

def chkQ (a2 : Bool) (ax ay a5 a6 a7 : Nat) : Bool :=
  force (packG ⟨a2, ax, ay, a5, a6, a7, 0, 0, 0, 0, 0, 0, 0⟩) fun Gp =>
    !srchG Gp (leafQ (part7 a2 ax ay a5 a6 a7)) 8 0 (fun _ => 0) 7

end LeapsInBounds.Proofs.BookRamsey4722.No7D
