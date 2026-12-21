module

public import LeapsInBounds.Proofs.BookRamsey4722.Basic

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722

open Finset

section F2

variable {S T : Type*} [DecidableEq T] [Fintype T]

def colCount (I : Finset S) (R : S → Finset T) (w : T) : Finset S := I.filter fun i => w ∈ R i

theorem sum_card_rows (I : Finset S) (R : S → Finset T) :
    ∑ i ∈ I, (R i).card = ∑ w, (colCount I R w).card := by
  simp only [colCount, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, ← card_eq_sum_ones, ← card_eq_sum_ones]
  congr 1
  ext w; simp

theorem sum_card_inter (I : Finset S) (R : S → Finset T) :
    ∑ p ∈ I.offDiag, (R p.1 ∩ R p.2).card = ∑ w, (colCount I R w).offDiag.card := by
  have : ∀ w, (colCount I R w).offDiag = I.offDiag.filter fun p => w ∈ R p.1 ∧ w ∈ R p.2 := by
    intro w; ext p; simp [colCount, mem_offDiag]; tauto
  simp only [this, card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter, ← card_eq_sum_ones, ← card_eq_sum_ones]
  congr 1
  ext w; simp

theorem pointwise (q k : ℕ) : 2 * (k : ℤ) * q ≤ (q * q - q : ℕ) + k * (k + 1) := by
  have hq : (q * q - q : ℕ) = (q : ℤ) * q - q := by
    rw [Nat.cast_sub (Nat.le_mul_self q)]; push_cast; ring
  rw [hq]
  rcases le_or_gt (q : ℤ) k with h | h
  · nlinarith
  · nlinarith

theorem f2 (I : Finset S) (R : S → Finset T) (k : ℕ) :
    2 * (k : ℤ) * ∑ i ∈ I, ((R i).card : ℤ) ≤
      ∑ p ∈ I.offDiag, ((R p.1 ∩ R p.2).card : ℤ) + Fintype.card T * (k * (k + 1)) := by
  have h1 : ∑ i ∈ I, ((R i).card : ℤ) = ∑ w, ((colCount I R w).card : ℤ) := by
    exact_mod_cast sum_card_rows I R
  have h2 : ∑ p ∈ I.offDiag, ((R p.1 ∩ R p.2).card : ℤ) = ∑ w, ((colCount I R w).offDiag.card : ℤ) := by
    exact_mod_cast sum_card_inter I R
  have h3 : (Fintype.card T : ℤ) * (k * (k + 1)) = ∑ _w : T, ((k : ℤ) * (k + 1)) := by
    rw [sum_const, card_univ, nsmul_eq_mul]
  rw [h1, h2, mul_sum, h3, ← sum_add_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [offDiag_card]
  exact pointwise _ k

theorem prefix_kill (I : Finset S) (R : S → Finset T) (k : ℕ) (Ubar : S → S → ℤ)
    (hU : ∀ p ∈ I.offDiag, ((R p.1 ∩ R p.2).card : ℤ) ≤ Ubar p.1 p.2)
    (hkill : ∑ p ∈ I.offDiag, Ubar p.1 p.2 + Fintype.card T * (k * (k + 1)) <
      2 * (k : ℤ) * ∑ i ∈ I, ((R i).card : ℤ)) : False := by
  have := f2 I R k
  have := sum_le_sum hU
  linarith

end F2

theorem twice_b (q r : ℤ) : 2 * (11 * (q * (q - 1) / 2) + q * r) = 2 * q * (11 * q + r) - 11 * q * (q + 1) := by
  have : 2 * (q * (q - 1) / 2) = q * (q - 1) := Int.mul_ediv_cancel' (Int.even_mul_pred_self q).two_dvd
  linear_combination 11 * this

theorem clip (di dj hi : ℤ) (hh : hi ≤ 3) (hdi : 6 ≤ di) (hdj : dj ≤ 11) :
    3 - 1 ≤ di - 1 - hi ∧ di + dj - 14 - 1 ≤ di - 1 - hi := by
  constructor <;> omega

section Bbar

variable {α : Type*} [DecidableEq α]

def bbar [Fintype α] (P : Finset α) (F : α → α → Prop) [DecidableRel F] (d : α → ℤ) (i j : α) : ℤ :=
  (if i ∈ P ∨ j ∈ P then (if F i j then 3 else d i + d j - 14) else max 3 (d i + d j - 14))
    - 1 - ∑ v, (if F i v ∧ F j v then 1 else 0)

def kv (F : α → α → Prop) [DecidableRel F] (I : Finset α) (v : α) : ℤ := ∑ j ∈ I, if F v j then 1 else 0

theorem sum_offDiag (I : Finset α) (f : α → α → ℤ) :
    ∑ p ∈ I.offDiag, f p.1 p.2 = ∑ i ∈ I, ∑ j ∈ I, f i j - ∑ i ∈ I, f i i := by
  have e : I.offDiag = (I ×ˢ I).filter fun p => p.1 ≠ p.2 := by
    ext p; simp [mem_offDiag, and_assoc]
  rw [e, sum_filter, sum_product, eq_sub_iff_add_eq, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have : ∑ j ∈ I, f i j = ∑ j ∈ I, (if i ≠ j then f i j else 0) + ∑ j ∈ I, (if i = j then f i j else 0) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by split_ifs <;> simp_all
  rw [this, sum_ite_eq]; simp_all

variable (P : Finset α) (F : α → α → Prop) [DecidableRel F] (d : α → ℤ) (I : Finset α)

theorem bbar_split [Fintype α] (hF : ∀ i j, F i j → i ∈ P ∨ j ∈ P) (hd : ∀ i, 8 ≤ d i ∧ d i ≤ 10) (i j : α) :
    bbar P F d i j = (d i + d j - 15) + (if F i j then 17 - d i - d j else 0)
      + (if i ∉ P ∧ j ∉ P ∧ d i = 8 ∧ d j = 8 then 1 else 0) - ∑ v, (if F i v ∧ F j v then 1 else 0) := by
  have hi := hd i; have hj := hd j
  unfold bbar
  by_cases hdec : i ∈ P ∨ j ∈ P
  · have h8 : ¬ (i ∉ P ∧ j ∉ P ∧ d i = 8 ∧ d j = 8) := by tauto
    simp only [hdec, h8, ↓reduceIte]
    split_ifs <;> ring
  · have hnF : ¬ F i j := fun h => hdec (hF i j h)
    simp only [hdec, hnF, ↓reduceIte]
    by_cases h88 : d i = 8 ∧ d j = 8
    · have : i ∉ P ∧ j ∉ P ∧ d i = 8 ∧ d j = 8 := ⟨fun h => hdec (Or.inl h), fun h => hdec (Or.inr h), h88⟩
      norm_num [this, h88.1, h88.2]
    · have : ¬ (i ∉ P ∧ j ∉ P ∧ d i = 8 ∧ d j = 8) := fun h => h88 ⟨h.2.2.1, h.2.2.2⟩
      simp only [this, ↓reduceIte, max_eq_right (show (3 : ℤ) ≤ d i + d j - 14 by omega)]; ring

theorem sum_base : ∑ p ∈ I.offDiag, (d p.1 + d p.2 - 15) =
    2 * ((I.card : ℤ) - 1) * ∑ i ∈ I, d i - 15 * (I.card * ((I.card : ℤ) - 1)) := by
  rw [sum_offDiag I (fun i j => d i + d j - 15)]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  ring

theorem sum_red (hirr : ∀ i, ¬ F i i) (hsymm : ∀ i j, F i j → F j i) :
    ∑ p ∈ I.offDiag, (if F p.1 p.2 then 17 - d p.1 - d p.2 else 0) = ∑ v ∈ I, (17 - 2 * d v) * kv F I v := by
  rw [sum_offDiag I (fun i j => if F i j then 17 - d i - d j else 0)]
  simp only [hirr, ↓reduceIte, sum_const_zero, sub_zero, kv, mul_sum]
  have e : ∀ i j, (if F i j then 17 - d i - d j else (0 : ℤ)) =
      (17 - d i) * (if F i j then 1 else 0) - d j * (if F j i then 1 else 0) := by
    intro i j
    by_cases h : F i j
    · simp only [h, hsymm i j h, ↓reduceIte]; ring
    · have : ¬ F j i := fun h' => h (hsymm j i h')
      simp only [h, this, ↓reduceIte]; ring
  simp only [e, sum_sub_distrib]
  rw [sum_comm (f := fun i j => d j * (if F j i then (1 : ℤ) else 0))]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem sum_88 :
    ∑ p ∈ I.offDiag, (if p.1 ∉ P ∧ p.2 ∉ P ∧ d p.1 = 8 ∧ d p.2 = 8 then (1 : ℤ) else 0) =
      ((I.filter fun i => i ∉ P ∧ d i = 8).card : ℤ) * (((I.filter fun i => i ∉ P ∧ d i = 8).card : ℤ) - 1) := by
  rw [sum_offDiag I (fun i j => if i ∉ P ∧ j ∉ P ∧ d i = 8 ∧ d j = 8 then (1 : ℤ) else 0)]
  have e : ∀ i j, (if i ∉ P ∧ j ∉ P ∧ d i = 8 ∧ d j = 8 then (1 : ℤ) else 0) =
      (if i ∉ P ∧ d i = 8 then 1 else 0) * (if j ∉ P ∧ d j = 8 then 1 else 0) := by
    intro i j
    rw [ite_zero_mul_ite_zero, one_mul]
    exact if_congr (by tauto) rfl rfl
  simp only [e, ← mul_sum, ← sum_mul, card_filter]
  push_cast
  have : ∀ i, (if i ∉ P ∧ d i = 8 then (1 : ℤ) else 0) * (if i ∉ P ∧ d i = 8 then 1 else 0) =
      (if i ∉ P ∧ d i = 8 then 1 else 0) := fun i => by split_ifs <;> simp
  simp only [this]
  ring

theorem sum_common [Fintype α] (hsymm : ∀ i j, F i j → F j i) :
    ∑ p ∈ I.offDiag, ∑ v, (if F p.1 v ∧ F p.2 v then (1 : ℤ) else 0) = ∑ v, kv F I v * (kv F I v - 1) := by
  rw [sum_offDiag I (fun i j => ∑ v, if F i v ∧ F j v then (1 : ℤ) else 0)]
  have e : ∀ i j v, (if F i v ∧ F j v then (1 : ℤ) else 0) =
      (if F v i then 1 else 0) * (if F v j then 1 else 0) := by
    intro i j v
    have a1 : F v i ↔ F i v := ⟨hsymm v i, hsymm i v⟩
    have b1 : F v j ↔ F j v := ⟨hsymm v j, hsymm j v⟩
    simp only [a1, b1]
    rw [ite_zero_mul_ite_zero, one_mul]
  simp only [e]
  have h1 : ∑ i ∈ I, ∑ j ∈ I, ∑ v, (if F v i then (1 : ℤ) else 0) * (if F v j then 1 else 0) =
      ∑ v, kv F I v * kv F I v := by
    calc _ = ∑ i ∈ I, ∑ v, ∑ j ∈ I, (if F v i then (1 : ℤ) else 0) * (if F v j then 1 else 0) :=
          sum_congr rfl fun i _ => sum_comm
      _ = ∑ v, ∑ i ∈ I, ∑ j ∈ I, (if F v i then (1 : ℤ) else 0) * (if F v j then 1 else 0) := sum_comm
      _ = _ := sum_congr rfl fun v _ => by rw [kv, sum_mul_sum]
  have h2 : ∑ i ∈ I, ∑ v, (if F v i then (1 : ℤ) else 0) * (if F v i then 1 else 0) = ∑ v, kv F I v := by
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [kv]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [h1, h2, ← sum_sub_distrib]
  exact sum_congr rfl fun v _ => by ring

theorem bbar_sum [Fintype α] (hirr : ∀ i, ¬ F i i) (hsymm : ∀ i j, F i j → F j i) (hF : ∀ i j, F i j → i ∈ P ∨ j ∈ P)
    (hd : ∀ i, 8 ≤ d i ∧ d i ≤ 10) :
    ∑ p ∈ I.offDiag, bbar P F d p.1 p.2 =
      2 * ((I.card : ℤ) - 1) * ∑ i ∈ I, d i - 15 * (I.card * ((I.card : ℤ) - 1))
      + ((I.filter fun i => i ∉ P ∧ d i = 8).card : ℤ) * (((I.filter fun i => i ∉ P ∧ d i = 8).card : ℤ) - 1)
      - ∑ v, kv F I v * (kv F I v - 1) - ∑ v ∈ I, (2 * d v - 17) * kv F I v := by
  simp only [bbar_split P F d hF hd]
  rw [sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_base, sum_red F d I hirr hsymm, sum_88 P d I,
    sum_common F I hsymm]
  have : ∑ v ∈ I, (17 - 2 * d v) * kv F I v = - ∑ v ∈ I, (2 * d v - 17) * kv F I v := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun v _ => by ring
  rw [this]; ring

end Bbar

end LeapsInBounds.Proofs.BookRamsey4722
