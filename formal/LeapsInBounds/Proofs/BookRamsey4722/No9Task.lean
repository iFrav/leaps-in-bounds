module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Cut

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9B

structure Rec where
  L : List Nat
  es : List (Ent × List Nat)

def unK (x : Nat) : List (List Nat) := (List.range 9).map fun i => (List.range i).map fun r =>
  Nat.land (Nat.shiftRight x (Nat.mul 4 (Nat.add (Nat.div (Nat.mul i (Nat.sub i 1)) 2) r))) 15

def unX (d : Nat) (l : List Nat) : List (List Nat) :=
  l.map fun x => (List.range d).map fun i => Nat.land (Nat.shiftRight x (Nat.mul 12 i)) 4095

def slT (r k : Nat) : List Nat → Nat → List (Nat × Nat × Nat × Nat)
  | [], _ => []
  | s :: ss, a => (r, k, a, s) :: slT r k ss (Nat.add a s)
def entT (r : Nat) : Nat → List (Ent × List Nat) → List (Nat × Nat × Nat × Nat)
  | _, [] => []
  | k, e :: es => ((r, Nat.add k 1, 0, 0) :: slT r (Nat.add k 1) e.2 0) ++ entT r (Nat.add k 1) es
def recT : Nat → List Rec → List (Nat × Nat × Nat × Nat)
  | _, [] => []
  | r, R :: Rs => ((r, 0, 0, 0) :: entT r 0 R.es) ++ recT (Nat.add r 1) Rs

def sumN : List Nat → Nat
  | [] => 0
  | a :: as => Nat.add a (sumN as)

def runT (q : List Nat) (recs : List Rec) (t : Nat × Nat × Nat × Nat) : Bool :=
  let R := recs.getD t.1 ⟨[], []⟩
  cond (Nat.beq t.2.1 0)
    (eqK3 (kListB q R.L) (R.es.map fun e => e.1.Kt) && R.es.all fun e => Nat.beq (sumN e.2) e.1.dn.length)
    (let e := (R.es.getD (Nat.sub t.2.1 1) (⟨[], 0, []⟩, [])).1
     cond (Nat.beq t.2.2.2 0)
       (!(rsH mkCst (csB q) e.Kt (amsB R.L) e.d (bks e.dn) 9 0 [] [] (List.replicate 12 0)))
       (((e.dn.drop t.2.2.1).take t.2.2.2).all (nodeD (csB q) e.Kt (amsB R.L) e.d)))

def ckT (q : List Nat) (recs : List Rec) (j : Nat) : Bool := runT q recs ((recT 0 recs).getD j (0, 0, 0, 0))

def upto (P : Nat → Prop) : Nat → Nat → Prop
  | _, 0 => True
  | a, n + 1 => P a ∧ upto P (Nat.add a 1) n

end LeapsInBounds.Proofs.BookRamsey4722.No9B
