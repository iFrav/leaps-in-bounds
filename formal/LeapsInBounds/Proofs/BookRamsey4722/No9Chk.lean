module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Gen

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9G

def rsum (n : ℕ) (f : ℕ → ℕ) : ℕ := ((List.range n).map f).sum

def inter (L : List ℕ) (i j : ℕ) : ℕ := rsum 9 fun k => adjL L i k * adjL L j k

def lim (L : List ℕ) (i j : ℕ) : ℕ := if adjL L i j == 1 then 2 else 3

def Bv (L : List ℕ) (i j : ℕ) : ℕ := if i = j then 0 else lim L i j - inter L i j

def cc (qL : List ℕ) (i : ℕ) : ℕ := 5 + ty qL i

def delta (qL L : List ℕ) (i : ℕ) : ℕ := rsum 9 (Bv L i) - 3 * cc qL i

def hOk (qL L : List ℕ) : Bool :=
  (List.range 9).all fun i =>
    decide (3 * cc qL i ≤ rsum 9 (Bv L i)) && decide (delta qL L i + ty qL i ≤ 3) &&
      (List.range 9).all fun j => i == j || decide (inter L i j ≤ lim L i j)

def vecs : List ℕ → (ℕ → ℕ) → ℕ → List (List ℕ)
  | [], _, s => if s = 0 then [[]] else []
  | j :: js, cap, s =>
    (List.range (min (cap j) s + 1)).flatMap fun x => (vecs js cap (s - x)).map (x :: ·)

def Dlook (ds : List (List ℕ)) (i j : ℕ) : ℕ :=
  if i < j then (ds.getD i []).getD (j - i - 1) 0 else if j < i then (ds.getD j []).getD (i - j - 1) 0 else 0

def used (ds : List (List ℕ)) (i : ℕ) : ℕ := rsum i fun r => Dlook ds r i

def dExt (qL L : List ℕ) : List (List ℕ) → ℕ → ℕ → List (List (List ℕ))
  | ds, _, 0 => [ds]
  | ds, i, t + 1 =>
    if used ds i ≤ delta qL L i then
      (vecs (List.range' (i + 1) (8 - i)) (Bv L i) (delta qL L i - used ds i)).flatMap fun v =>
        dExt qL L (ds ++ [v]) (i + 1) t
    else []

def dList (qL L : List ℕ) : List (List (List ℕ)) := dExt qL L [] 0 9

def Kv (L : List ℕ) (ds : List (List ℕ)) (i j : ℕ) : ℕ := Bv L i j - Dlook ds i j

def triOk (qL L : List ℕ) (ds : List (List ℕ)) : Bool :=
  (List.range 9).all fun i => (List.range' (i + 1) (8 - i)).all fun j => (List.range' (j + 1) (8 - j)).all fun k =>
    decide (cc qL i + cc qL j + cc qL k ≤ 12 + Kv L ds i j + Kv L ds i k + Kv L ds j k)

def kList (qL L : List ℕ) : List (List (List ℕ)) := (dList qL L).filter (triOk qL L)

def dec (bz : List (ℕ × ℕ)) (w : ℕ) : List (ℕ × ℕ) := bz.map fun p => (p.1, p.2 - bit p.1 w)

def fits (bz : List (ℕ × ℕ)) (w : ℕ) : Bool := bz.all fun p => bit p.1 w == 0 || decide (0 < p.2)

def gdfs (ok : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → ℕ → ℕ → List (ℕ × List (ℕ × ℕ))
  | _, 0, k, bz, _, mask => if k = 0 then [(mask, bz)] else []
  | w, t + 1, k, bz, prev, mask =>
    (if k ≤ t then gdfs ok (w + 1) t k bz 0 mask else []) ++
      (if decide (0 < k) && ok w prev && fits bz w then gdfs ok (w + 1) t (k - 1) (dec bz w) 1 (mask + 2 ^ w)
        else [])

end LeapsInBounds.Proofs.BookRamsey4722.No9G
