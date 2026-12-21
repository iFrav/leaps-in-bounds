module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Bits

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9B

def getL : List (List Nat) → Nat → List Nat
  | [], _ => []
  | a :: _, 0 => a
  | _ :: as, n + 1 => getL as n
def bitN (x i : Nat) : Nat := Nat.land (Nat.shiftRight x i) 1
def adjB (L : List Nat) (i j : Nat) : Nat :=
  cond (Nat.blt i j) (bitN (getN L i) j) (cond (Nat.blt j i) (bitN (getN L j) i) 0)
def interB (L : List Nat) (i j : Nat) : Nat :=
  (List.range 9).foldl (fun s k => Nat.add s (Nat.mul (adjB L i k) (adjB L j k))) 0
def BvB (L : List Nat) (i j : Nat) : Nat :=
  cond (Nat.beq i j) 0 (Nat.sub (cond (Nat.beq (adjB L i j) 1) 2 3) (interB L i j))
def BT (L : List Nat) : List (List Nat) := (List.range 9).map fun i => (List.range 9).map (BvB L i)
def BvT (T : List (List Nat)) (i j : Nat) : Nat := getN (getL T i) j
def ccB (qL : List Nat) (i : Nat) : Nat := Nat.add 5 (getN qL i)
def deltaB (qL : List Nat) (T : List (List Nat)) (i : Nat) : Nat :=
  Nat.sub ((List.range 9).foldl (fun s j => Nat.add s (BvT T i j)) 0) (Nat.mul 3 (ccB qL i))
def vecsB : List Nat → (Nat → Nat) → Nat → List (List Nat)
  | [], _, s => cond (Nat.beq s 0) [[]] []
  | j :: js, cap, s => (List.range (Nat.add (cond (Nat.ble (cap j) s) (cap j) s) 1)).flatMap fun x =>
    (vecsB js cap (Nat.sub s x)).map (x :: ·)
def DlookB (ds : List (List Nat)) (i j : Nat) : Nat :=
  cond (Nat.blt i j) (getN (getL ds i) (Nat.sub (Nat.sub j i) 1))
    (cond (Nat.blt j i) (getN (getL ds j) (Nat.sub (Nat.sub i j) 1)) 0)
def usedB (ds : List (List Nat)) (i : Nat) : Nat := (List.range i).foldl (fun s r => Nat.add s (DlookB ds r i)) 0

def okAll (qL : List Nat) (T ds : List (List Nat)) (i : Nat) : Bool :=
  (List.range' i (Nat.sub 9 i)).all fun j => Nat.ble (usedB ds j) (deltaB qL T j)
def dExtB (qL : List Nat) (T : List (List Nat)) : List (List Nat) → Nat → Nat → List (List (List Nat))
  | ds, _, 0 => [ds]
  | ds, i, t + 1 => cond (okAll qL T ds i)
      ((vecsB (List.range' (Nat.add i 1) (Nat.sub 8 i)) (BvT T i) (Nat.sub (deltaB qL T i) (usedB ds i))).flatMap
        fun v => dExtB qL T (ds ++ [v]) (Nat.add i 1) t) []
def KvB (T ds : List (List Nat)) (i j : Nat) : Nat := Nat.sub (BvT T i j) (DlookB ds i j)
def triB (qL : List Nat) (T ds : List (List Nat)) : Bool :=
  (List.range 9).all fun i => (List.range' (Nat.add i 1) (Nat.sub 8 i)).all fun j =>
    (List.range' (Nat.add j 1) (Nat.sub 8 j)).all fun k =>
      Nat.ble (Nat.add (Nat.add (ccB qL i) (ccB qL j)) (ccB qL k))
        (Nat.add (Nat.add (Nat.add 12 (KvB T ds i j)) (KvB T ds i k)) (KvB T ds j k))

def ktOf (T ds : List (List Nat)) : List (List Nat) := (List.range 9).map fun i => (List.range i).map (KvB T ds i)
def kListB (qL L : List Nat) : List (List (List Nat)) :=
  ((dExtB qL (BT L) [] 0 9).filter (triB qL (BT L))).map (ktOf (BT L))
def csB (qL : List Nat) : List Nat := (List.range 9).map (ccB qL)
def amB (L : List Nat) (i : Nat) : Nat :=
  (List.range 9).foldl (fun s j => Nat.add s (Nat.mul (adjB L i j) (Nat.shiftLeft 1 j))) 0
def amsB (L : List Nat) : List Nat := (List.range 9).map (amB L)

def deadB (qL L : List Nat) : Bool :=
  (kListB qL L).all fun Kt => !rs mkCst (csB qL) Kt (amsB L) 9 0 [] [] (List.replicate 12 0)

end LeapsInBounds.Proofs.BookRamsey4722.No9B
