module

public import LeapsInBounds.Proofs.BookRamsey4722.Compose

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Gen

open Finset

def dT (t : ℕ) : ℕ := 8 + t / 4

def hT (t : ℕ) : ℕ := t % 4

def cT (t : ℕ) : ℕ := dT t - 1 - hT t

def eT (t : ℕ) : ℕ := hT t * hT t + (2 * dT t) * hT t + 200 - 18 * hT t - 18 * dT t

theorem eT_eq : ∀ t < 12, (eT t : ℤ) =
    (hT t : ℤ) * (hT t - 1) + (2 * (dT t : ℤ) - 17) * hT t - 18 * dT t + 200 := by decide

def profCond (E X hs : ℕ) : Bool :=
  Nat.beq (hs % 2) 0 && Nat.ble (E + 2 * (X / 11) * X) (650 + 11 * (X / 11) * (X / 11 + 1))

def leafP (L : List ℕ) (key E X hs : ℕ) : Bool := !profCond E X hs || memN key L

def enumStep (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (t rem key E X hs : ℕ) : Bool :=
  allN (fun c => ih (t + 1) (rem - c) (key + c * 16 ^ t) (E + c * eT t) (X + c * cT t) (hs + c * hT t)) (rem + 1)

noncomputable def enumV (L : List ℕ) (k : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun t rem key E X hs => leafP L (key + rem * 16 ^ t) (E + rem * eT t) (X + rem * cT t) (hs + rem * hT t))
    (fun _ ih => enumStep ih) k

theorem enumV_sound (L : List ℕ) (k : ℕ) : ∀ t rem key E X hs, t + k = 11 → enumV L k t rem key E X hs = true →
    ∀ n : ℕ → ℕ, ∑ s ∈ Ico t 12, n s = rem →
      leafP L (key + ∑ s ∈ Ico t 12, n s * 16 ^ s) (E + ∑ s ∈ Ico t 12, n s * eT s)
        (X + ∑ s ∈ Ico t 12, n s * cT s) (hs + ∑ s ∈ Ico t 12, n s * hT s) = true := by
  induction k with
  | zero =>
    intro t rem key E X hs ht h n hn
    obtain rfl : t = 11 := by omega
    simp only [show Ico 11 12 = {11} by rfl, sum_singleton] at hn ⊢
    subst hn; exact h
  | succ k ih =>
    intro t rem key E X hs ht h n hn
    have hsplit : ∀ f : ℕ → ℕ, ∑ s ∈ Ico t 12, f s = f t + ∑ s ∈ Ico (t + 1) 12, f s :=
      fun f => sum_eq_sum_Ico_succ_bot (by omega) f
    rw [hsplit] at hn
    have h' := (allN_iff _ _).1 h (n t) (by omega)
    have := ih (t + 1) (rem - n t) _ _ _ _ (by omega) h' n (by omega)
    simp only [hsplit, ← Nat.add_assoc]
    exact this

def keyOf (n : ℕ → ℕ) : ℕ := ∑ s ∈ range 12, n s * 16 ^ s

theorem enum_cover (L : List ℕ) (h : enumV L 11 0 10 0 0 0 0 = true) (n : ℕ → ℕ)
    (hn : ∑ s ∈ range 12, n s = 10)
    (hc : profCond (∑ s ∈ range 12, n s * eT s) (∑ s ∈ range 12, n s * cT s) (∑ s ∈ range 12, n s * hT s) = true) :
    keyOf n ∈ L := by
  have hr : range 12 = Ico 0 12 := by rw [range_eq_Ico]
  rw [hr] at hn hc
  have := enumV_sound L 11 0 10 0 0 0 0 rfl h n hn
  simp only [zero_add] at this
  simp only [leafP, hc, Bool.not_true, Bool.false_or, memN_iff] at this
  rw [keyOf, hr]; exact this

noncomputable def chunkOk (L : List ℕ) (p : ℕ × ℕ × ℕ) : Bool :=
  enumV L 8 3 (10 - p.1 - p.2.1 - p.2.2) (p.1 + p.2.1 * 16 + p.2.2 * 256)
    (p.1 * eT 0 + p.2.1 * eT 1 + p.2.2 * eT 2) (p.1 * cT 0 + p.2.1 * cT 1 + p.2.2 * cT 2)
    (p.1 * hT 0 + p.2.1 * hT 1 + p.2.2 * hT 2)

theorem sum_range12 (f : ℕ → ℕ) : ∑ s ∈ range 12, f s = f 0 + f 1 + f 2 + ∑ s ∈ Ico 3 12, f s := by
  rw [← sum_range_add_sum_Ico f (show 3 ≤ 12 by norm_num)]
  simp [sum_range_succ]

theorem enum_cover3 (L : List ℕ) (P : List (ℕ × ℕ × ℕ)) (hP : ∀ a b c, a + b + c ≤ 10 → (a, b, c) ∈ P)
    (hall : P.all (chunkOk L) = true) (n : ℕ → ℕ) (hn : ∑ s ∈ range 12, n s = 10)
    (hc : profCond (∑ s ∈ range 12, n s * eT s) (∑ s ∈ range 12, n s * cT s) (∑ s ∈ range 12, n s * hT s) = true) :
    keyOf n ∈ L := by
  rw [sum_range12] at hn
  have hmem := hP (n 0) (n 1) (n 2) (by omega)
  have hch := (List.all_eq_true.1 hall) _ hmem
  have := enumV_sound L 8 3 _ _ _ _ _ rfl hch n (by simp only; omega)
  simp only [leafP, Bool.or_eq_true, Bool.not_eq_true', memN_iff] at this
  rw [sum_range12, sum_range12, sum_range12] at hc
  rcases this with h | h
  · rw [h] at hc; exact absurd hc (by decide)
  · rw [keyOf, sum_range12]
    convert h using 2
    ring

end LeapsInBounds.Proofs.BookRamsey4722.Gen
