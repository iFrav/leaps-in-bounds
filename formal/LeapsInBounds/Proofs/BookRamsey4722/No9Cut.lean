module

public import LeapsInBounds.Proofs.BookRamsey4722.No9KB

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9B

def stepC (cnt : List Nat) (m : Nat) : List Nat := (List.range 12).map fun w => Nat.add (getN cnt w) (cond (tb m w) 1 0)
def cntOf (Xs : List Nat) : List Nat := Xs.foldl stepC (List.replicate 12 0)
def qsOf (Xs : List Nat) : List Pl := Xs.map fun x => cntL PSc x ⟨0, 0, 0, 0⟩
def eqL : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && eqL as bs
  | _, _ => false
def eqLL : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | a :: as, b :: bs => eqL a b && eqLL as bs
  | _, _ => false
def eqK3 : List (List (List Nat)) → List (List (List Nat)) → Bool
  | [], [] => true
  | a :: as, b :: bs => eqLL a b && eqK3 as bs
  | _, _ => false
def memL (Xs : List Nat) : List (List Nat) → Bool
  | [] => false
  | y :: ys => eqL Xs y || memL Xs ys
def keyX (Xs : List Nat) : Nat := Nat.mod (Xs.foldl Nat.add 0) 64

def bks (dn : List (List Nat)) : List (List (List Nat)) :=
  (List.range 64).map fun k => dn.filter fun Xs => Nat.beq (keyX Xs) k
def rsH (C : Cst) (cs : List Nat) (Kt : List (List Nat)) (ams : List Nat) (d : Nat) (db : List (List (List Nat))) :
    Nat → Nat → List Nat → List Pl → List Nat → Bool
  | 0, _, Xs, Qs, _ => starsS C ams Xs Qs
  | t + 1, i, Xs, Qs, cnt => cond (Nat.beq i d) (!(memL Xs (db.getD (keyX Xs) [])))
    (anyL (fun m => rsH C cs Kt ams d db t (i + 1) (Xs ++ [m]) (Qs ++ [cntL C.Ps m ⟨0, 0, 0, 0⟩]) (stepC cnt m)) 4096
      (candS C (getN cs i) ((Kt.getD i []).take i) Xs Qs cnt))

def nodeD (cs : List Nat) (Kt : List (List Nat)) (ams : List Nat) (d : Nat) (Xs : List Nat) : Bool :=
  !(rs mkCst cs Kt ams (Nat.sub 9 d) d Xs (qsOf Xs) (cntOf Xs))

structure Ent where
  Kt : List (List Nat)
  d : Nat
  dn : List (List Nat)

def deadH (qL L : List Nat) (D : List Ent) : Bool :=
  eqK3 (kListB qL L) (D.map Ent.Kt) &&
    D.all fun e => !(rsH mkCst (csB qL) e.Kt (amsB L) e.d (bks e.dn) 9 0 [] [] (List.replicate 12 0))

end LeapsInBounds.Proofs.BookRamsey4722.No9B
