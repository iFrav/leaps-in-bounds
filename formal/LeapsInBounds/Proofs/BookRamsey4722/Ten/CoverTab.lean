module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Gen10Sound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10

def tauX (x i : ℕ) : ℕ := x / 16 ^ i % 16
def degL (L : List ℕ) (i : ℕ) : ℕ := ((List.range 10).map fun k => adjL L i k).sum
def cmL (L : List ℕ) (i j : ℕ) : ℕ := ((List.range 10).map fun k => adjL L i k * adjL L j k).sum

def entOK (R : List ℕ) (L : List ℕ) (x : ℕ) : Bool :=
  if x < 2 ^ 40 then
    x / 16 < 10 && x % 16 < 10 && x / 16 != x % 16 && adjL L (x / 16) (x % 16) == 0 &&
      decide (degL L (x / 16) + degL L (x % 16) < 2 + cmL L (x / 16) (x % 16))
  else
    x / 2 ^ 40 - 1 < R.length &&
      (List.range 10).all (fun i => tauX x i < 10) &&
      (List.range 10).all (fun i => (List.range 10).all fun j => i == j || tauX x i != tauX x j) &&
      (List.range 10).all fun i => (List.range 10).all fun j =>
        adjL L (tauX x i) (tauX x j) == bit (R.getD (x / 2 ^ 40 - 1) 0) (10 * i + j)

def qOf (s : List ℕ) : List ℕ := s.map (3 - ·)

def chunkOK (R : List ℕ) (s : List ℕ) (k : ℕ) (tab : List ℕ) : Bool :=
  (ext (qOf s) (pfx (qOf s) 3 k) 3 7).length == tab.length &&
    ((ext (qOf s) (pfx (qOf s) 3 k) 3 7).zip tab).all fun p => entOK R p.1 p.2

def subOK (R : List ℕ) (s : List ℕ) (k j : ℕ) (tab : List ℕ) : Bool :=
  (ext (qOf s) (pfx (qOf s) 3 k ++ [(rowCands (qOf s) (pfx (qOf s) 3 k) 3).getD j 0]) 4 6).length == tab.length &&
    ((ext (qOf s) (pfx (qOf s) 3 k ++ [(rowCands (qOf s) (pfx (qOf s) 3 k) 3).getD j 0]) 4 6).zip tab).all
      fun p => entOK R p.1 p.2

def ChunkSpec (R : List ℕ) (s : List ℕ) (k : ℕ) (Tk : List (List ℕ)) : Prop :=
  chunkOK R s k (Tk.getD 0 []) = true ∨
    ∀ j < (rowCands (qOf s) (pfx (qOf s) 3 k) 3).length, subOK R s k j (Tk.getD j []) = true

def TabSpec (R : List ℕ) (s : List ℕ) (T : List (List (List ℕ))) : Prop :=
  ∀ k < (genL (qOf s) 3).length, ChunkSpec R s k (T.getD k [])

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10
