module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverReps

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T00

set_option maxRecDepth 100000

def s : List ℕ := [0, 0, 3, 3, 3, 3, 3, 3, 3, 3]

def T : List (List (List ℕ)) := [
  [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]]

theorem nP : (genL (qOf s) 3).length = 1 := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T00
