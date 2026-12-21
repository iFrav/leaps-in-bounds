module

public import Mathlib.Data.List.Basic

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9G

def bit (x i : ℕ) : ℕ := Nat.shiftRight x i % 2

def cnt (A : List ℕ) (i : ℕ) : ℕ := (A.map fun a => bit a i).sum

def same (A : List ℕ) (j j' : ℕ) : Bool := A.all fun a => bit a j == bit a j'

def ty (q : List ℕ) (j : ℕ) : ℕ := q.getD j 0

def runOk (q A : List ℕ) (i m : ℕ) : Bool :=
  (List.range' (i + 1) (8 - i)).all fun j =>
    (List.range' (j + 1) (8 - j)).all fun j' =>
      !(bit m j == 1 && ty q j == ty q j' && same A j j') || bit m j' == 1

def subs : List ℕ → ℕ → List ℕ
  | [], 0 => [0]
  | [], _ + 1 => []
  | _ :: js, 0 => subs js 0
  | j :: js, k + 1 => subs js (k + 1) ++ (subs js k).map fun m => m + 2 ^ j

def cands (i k : ℕ) : List ℕ := subs (List.range' (i + 1) (8 - i)) k

def rowCands (q A : List ℕ) (i : ℕ) : List ℕ :=
  if cnt A i ≤ 3 - ty q i then (cands i (3 - ty q i - cnt A i)).filter (runOk q A i) else []

def genL (q : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | i + 1 => (genL q i).flatMap fun A => (rowCands q A i).map fun m => A ++ [m]

def leaves (q : List ℕ) : List (List ℕ) := genL q 9

def ext (q : List ℕ) : List ℕ → ℕ → ℕ → List (List ℕ)
  | A, _, 0 => [A]
  | A, i, t + 1 => (rowCands q A i).flatMap fun m => ext q (A ++ [m]) (i + 1) t

def pfx (q : List ℕ) (d k : ℕ) : List ℕ := (genL q d).getD k []

def adjL (L : List ℕ) (i j : ℕ) : ℕ :=
  if i < j then bit (L.getD i 0) j else if j < i then bit (L.getD j 0) i else 0

def Q3 : List ℕ := [3, 0, 0, 0, 0, 0, 0, 0, 0]
def Q21 : List ℕ := [2, 1, 0, 0, 0, 0, 0, 0, 0]
def Q111 : List ℕ := [1, 1, 1, 0, 0, 0, 0, 0, 0]

end LeapsInBounds.Proofs.BookRamsey4722.No9G
