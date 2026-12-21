module

public import LeapsInBounds.Proofs.BookRamsey4722.Witness

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Gen

def forceN {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceN_eq {α : Type} (n : ℕ) (k : ℕ → α) : forceN n k = k n := by cases n <;> rfl

def row (A v : ℕ) : ℕ := (A >>> (16 * v)) % 1024

def pc10 (x : ℕ) : ℕ :=
  forceN (x - ((x >>> 1) &&& 341)) fun y1 =>
  forceN ((y1 &&& 819) + ((y1 >>> 2) &&& 819)) fun y2 =>
  forceN ((y2 + (y2 >>> 4)) &&& 783) fun y3 =>
  (y3 + (y3 >>> 8)) &&& 31

def allN (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allN p n && p n

def sameKey (dP hP i A j j' : ℕ) : Bool :=
  Nat.beq (fldN dP j) (fldN dP j') && Nat.beq (fldN hP j) (fldN hP j') &&
    Nat.beq (row A j % (1 <<< i)) (row A j' % (1 <<< i))

def closedOk (dP hP i A j : ℕ) : Bool :=
  allN (fun j' => !Nat.blt j j' || !sameKey dP hP i A j j' || Nat.beq (bitN A (16 * i + j')) 1) 10

def pairOne (dP cP i A j : ℕ) : Bool :=
  forceN (pc10 (row A i &&& row A j)) fun p =>
  forceN (p + fldN cP i + fldN cP j) fun s =>
  cond (Nat.beq (bitN A (16 * i + j)) 1) (Nat.ble p 2 && Nat.ble s 13)
    (Nat.ble (p + 15) (fldN dP i + fldN dP j) && Nat.ble (s + 4) (fldN dP i + fldN dP j))

def pairOkN (dP cP i A : ℕ) : Bool := allN (pairOne dP cP i A) i

def degOkN (i R : ℕ) : Bool := allN (fun j => !Nat.blt i j || Nat.ble (fldN R j) (8 - i)) 10

def kN (A I v : ℕ) : ℕ := pc10 (row A v &&& I)

def wPos (d : ℕ) : ℕ := if d = 9 then 1 else if d = 10 then 3 else 0

def wNeg (d : ℕ) : ℕ := if d = 8 then 1 else 0

def f2CheckF (dP cP i A I : ℕ) : Bool :=
  forceN (pc10 I) fun n =>
  forceN (sumN (fun v => bitN I v * fldN dP v) 10) fun D =>
  forceN (sumN (fun v => bitN I v * fldN cP v) 10) fun C =>
  forceN (sumN (fun v => bitN I v * (if fldN dP v = 8 ∧ i < v then 1 else 0)) 10) fun n8u =>
  forceN (sumN (fun v => forceN (kN A I v) fun k => k * k + bitN I v * wPos (fldN dP v) * k) 10) fun KP =>
  forceN (sumN (fun v => forceN (kN A I v) fun k => k + bitN I v * wNeg (fldN dP v) * k) 10) fun KN =>
  forceN (C / 11) fun q =>
  Nat.blt (2 * n * D + 15 * n + n8u * n8u + KN + 11 * q + 11 * q * q)
    (2 * D + 15 * n * n + n8u + KP + 2 * q * C)

def rowEnd (dP cP : ℕ) (next : ℕ → ℕ → ℕ → ℕ) (i A R s : ℕ) : ℕ :=
  cond (pairOkN dP cP i A && degOkN i R)
    (forceN (s % 1024) fun I => forceN (s / 1024) fun s1 =>
      cond (Nat.blt 0 I && f2CheckF dP cP i A I) (2 * s1 + 1) (next A R s1))
    (2 * s + 1)

def dfsStep (dP hP i m : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → ℕ) (left A R s : ℕ) : ℕ :=
  cond (Nat.blt (m + 1) left) (2 * s + 1)
    (cond (Nat.blt 0 left && Nat.blt 0 (fldN R (i + m + 1)) && closedOk dP hP i A (i + m + 1))
      (forceN (ih (left - 1) (A ||| (1 <<< (16 * i + (i + m + 1))) ||| (1 <<< (16 * (i + m + 1) + i)))
          (R - (1 <<< (4 * (i + m + 1)))) s) fun r1 =>
        cond (Nat.beq (r1 % 2) 0) r1 (ih left A R (r1 / 2)))
      (ih left A R s))

noncomputable def rowDFS (dP hP i : ℕ) (fin : ℕ → ℕ → ℕ → ℕ → ℕ) (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ) fin (fun m ih => dfsStep dP hP i m ih) m

def finRow (dP cP i : ℕ) (next : ℕ → ℕ → ℕ → ℕ) (left A R s : ℕ) : ℕ :=
  cond (Nat.beq left 0) (rowEnd dP cP next i A R s) (2 * s + 1)

noncomputable def genRows (leafOk : ℕ → ℕ → Bool) (dP hP cP t : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ)
    (fun _ A R s => 2 * s + cond (leafOk A R) 1 0)
    (fun _ ih i A R s => rowDFS dP hP i (finRow dP cP i (ih (i + 1))) (9 - i) (fldN R i) A R s) t

def rowDFSC (dP hP i : ℕ) (fin : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0 => fin
  | m + 1 => dfsStep dP hP i m (rowDFSC dP hP i fin m)

def genRowsC (leafOk : ℕ → ℕ → Bool) (dP hP cP : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0 => fun _ A R s => 2 * s + cond (leafOk A R) 1 0
  | t + 1 => fun i A R s =>
    rowDFSC dP hP i (finRow dP cP i (genRowsC leafOk dP hP cP t (i + 1))) (9 - i) (fldN R i) A R s

end LeapsInBounds.Proofs.BookRamsey4722.Gen
