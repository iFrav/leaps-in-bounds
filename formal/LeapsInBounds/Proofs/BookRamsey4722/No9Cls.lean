module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Gen

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9G

def pv (σ : List ℕ) (i : ℕ) : ℕ := σ.getD i 0 % 9

def injOk (σ : List ℕ) : Bool :=
  (List.range 9).all fun i => (List.range 9).all fun j => i == j || !(pv σ i == pv σ j)

def leafOk (qL L σ R : List ℕ) : Bool :=
  injOk σ && (List.range 9).all fun i =>
    ty qL (pv σ i) == ty qL i && (List.range 9).all fun j => adjL L (pv σ i) (pv σ j) == adjL R i j

def clsChunk (qL : List ℕ) (reps : List (List ℕ)) (d k : ℕ) (tab : List (List ℕ × ℕ)) : Bool :=
  let ls := ext qL (pfx qL d k) d (9 - d)
  ls.length == tab.length && (ls.zip tab).all fun e => decide (e.2.2 < reps.length) && leafOk qL e.1 e.2.1 (reps.getD e.2.2 [])

end LeapsInBounds.Proofs.BookRamsey4722.No9G
