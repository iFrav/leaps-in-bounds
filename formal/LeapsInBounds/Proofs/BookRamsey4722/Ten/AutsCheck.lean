module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

open Rows

def autOK (rows : List Rw) (e : List Nat) (σ : List Nat) : Bool :=
  all10 (fun i => Nat.blt (σ.getD i 0) 10 &&
    Nat.beq (e.getD (σ.getD i 0) 0) (e.getD i 0) &&
    all10 (fun j => (Nat.beq i j || !Nat.beq (σ.getD i 0) (σ.getD j 0)) &&
      (bit (rowAt rows (σ.getD i 0)).a (σ.getD j 0) == bit (rowAt rows i).a j)))

def autsOK (rows : List Rw) (e : List Nat) (auts : List (List Nat)) : Bool :=
  auts.all (autOK rows e)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
