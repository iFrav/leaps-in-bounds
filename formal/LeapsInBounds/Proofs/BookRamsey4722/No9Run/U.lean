module

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9B

def unT (x : Nat) : List Nat × Nat :=
  ((List.range 9).map fun i => Nat.land (Nat.shiftRight x (Nat.mul 4 i)) 15, Nat.shiftRight x 36)

end LeapsInBounds.Proofs.BookRamsey4722.No9B
