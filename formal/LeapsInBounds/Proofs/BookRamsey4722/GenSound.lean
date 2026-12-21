module

public import LeapsInBounds.Proofs.BookRamsey4722.Gen

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Gen

open Finset

theorem bitN_eq (x k : ℕ) : bitN x k = if x.testBit k then 1 else 0 := by
  unfold bitN
  rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h | h <;> simp [h]

theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ v ∈ range n, f v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN, ih, sum_range_succ]

theorem sumN_fin (f : ℕ → ℕ) : (sumN f 10 : ℤ) = ∑ v : Fin 10, (f v : ℤ) := by
  rw [sumN_eq, Nat.cast_sum]
  exact (Fin.sum_univ_eq_sum_range (fun v => ((f v : ℕ) : ℤ)) 10).symm

theorem pc10_eq : ∀ x, x < 1024 → pc10 x = sumN (fun j => bitN x j) 10 := by decide +kernel

def bset (I : ℕ) : Finset (Fin 10) := univ.filter fun v => I.testBit v.val = true

def placed (i : ℕ) : Finset (Fin 10) := univ.filter fun x => x.val ≤ i

theorem sum_bit (I : ℕ) (f : Fin 10 → ℤ) : ∑ v : Fin 10, (bitN I v : ℤ) * f v = ∑ v ∈ bset I, f v := by
  rw [bset, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [bitN_eq]; split_ifs <;> simp

theorem bitN_row (A v j : ℕ) (hj : j < 10) : bitN (row A v) j = bitN A (16 * v + j) := by
  simp only [bitN_eq, row]
  rw [show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hj]

theorem bitN_land (x y j : ℕ) : bitN (x &&& y) j = bitN x j * bitN y j := by
  simp only [bitN_eq, Nat.testBit_and]
  cases x.testBit j <;> cases y.testBit j <;> simp

theorem pc10_card (I : ℕ) (hI : I < 1024) : (pc10 I : ℤ) = (bset I).card := by
  rw [pc10_eq _ hI, sumN_fin]
  have := sum_bit I (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; simp

theorem kN_eq (A I : ℕ) (hI : I < 1024) (v : Fin 10) : (kN A I v : ℤ) = kv (forced A) (bset I) v := by
  have hlt : row A v &&& I < 2 ^ 10 := Nat.and_lt_two_pow _ (by norm_num; exact hI)
  rw [kN, pc10_eq _ (by simpa using hlt), sumN_fin, kv, ← sum_bit I (fun j => if forced A v j then 1 else 0)]
  refine sum_congr rfl fun j _ => ?_
  rw [bitN_land, bitN_row _ _ _ j.isLt]; unfold forced
  simp only [bitN_eq]
  split_ifs <;> simp_all

theorem f2CheckF_sound (dP cP i A I : ℕ) (hI : I < 1024) {T : Type*} [Fintype T] [DecidableEq T]
    (hT : Fintype.card T = 11) (R : Fin 10 → Finset T)
    (hd : ∀ v : Fin 10, 8 ≤ fldN dP v ∧ fldN dP v ≤ 10) (hc : ∀ v : Fin 10, (R v).card = fldN cP v)
    (hirr : ∀ v, ¬ forced A v v) (hsymm : ∀ v j, forced A v j → forced A j v)
    (hpl : ∀ v j, forced A v j → v ∈ placed i ∨ j ∈ placed i)
    (hR : ∀ p ∈ (bset I).offDiag,
      ((R p.1 ∩ R p.2).card : ℤ) ≤ bbar (placed i) (forced A) (fun v => (fldN dP v : ℤ)) p.1 p.2)
    (h : f2CheckF dP cP i A I = true) : False := by
  set d : Fin 10 → ℤ := fun v => (fldN dP v : ℤ)
  have hd' : ∀ v, 8 ≤ d v ∧ d v ≤ 10 := fun v => by
    have := hd v; simp only [d]; exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  simp only [f2CheckF, forceN_eq, Nat.blt_eq] at h
  generalize hq : sumN (fun v => bitN I v * fldN cP v) 10 / 11 = q at h
  generalize hCN : sumN (fun v => bitN I v * fldN cP v) 10 = CN at h
  generalize hnN : pc10 I = nN at h
  generalize hDN : sumN (fun v => bitN I v * fldN dP v) 10 = DN at h
  generalize h8N : sumN (fun v => bitN I v * if fldN dP v = 8 ∧ i < v then 1 else 0) 10 = n8N at h
  generalize hKP : sumN (fun v => kN A I v * kN A I v + bitN I v * wPos (fldN dP v) * kN A I v) 10 = KP at h
  generalize hKN : sumN (fun v => kN A I v + bitN I v * wNeg (fldN dP v) * kN A I v) 10 = KN at h

  have en : (nN : ℤ) = (bset I).card := hnN ▸ pc10_card I hI
  have eD : (DN : ℤ) = ∑ v ∈ bset I, d v := by
    rw [← hDN, sumN_fin]; push_cast; exact sum_bit I d
  have eC : (CN : ℤ) = ∑ v ∈ bset I, (fldN cP v : ℤ) := by
    rw [← hCN, sumN_fin]; push_cast; exact sum_bit I _
  have e8 : (n8N : ℤ) = (((bset I).filter fun x => x ∉ placed i ∧ d x = 8).card : ℤ) := by
    rw [← h8N, sumN_fin]; push_cast
    refine (sum_bit I (fun v : Fin 10 => if fldN dP v = 8 ∧ i < v.val then (1 : ℤ) else 0)).trans ?_
    rw [card_filter]; push_cast
    refine sum_congr rfl fun v _ => ?_
    simp only [placed, d, mem_filter, mem_univ, true_and, not_le]
    split_ifs <;> simp_all
    omega
  have eKP : (KP : ℤ) = ∑ v, kv (forced A) (bset I) v * kv (forced A) (bset I) v
      + ∑ v ∈ bset I, (wPos (fldN dP v) : ℤ) * kv (forced A) (bset I) v := by
    rw [← hKP, sumN_fin]; push_cast
    simp only [kN_eq A I hI]
    rw [sum_add_distrib, ← sum_bit I (fun v => (wPos (fldN dP v) : ℤ) * kv (forced A) (bset I) v)]
    congr 1; exact sum_congr rfl fun v _ => by ring
  have eKN : (KN : ℤ) = ∑ v, kv (forced A) (bset I) v
      + ∑ v ∈ bset I, (wNeg (fldN dP v) : ℤ) * kv (forced A) (bset I) v := by
    rw [← hKN, sumN_fin]; push_cast
    simp only [kN_eq A I hI]
    rw [sum_add_distrib, ← sum_bit I (fun v => (wNeg (fldN dP v) : ℤ) * kv (forced A) (bset I) v)]
    congr 1; exact sum_congr rfl fun v _ => by ring
  have hw : ∑ v ∈ bset I, (2 * d v - 17) * kv (forced A) (bset I) v =
      ∑ v ∈ bset I, (wPos (fldN dP v) : ℤ) * kv (forced A) (bset I) v
        - ∑ v ∈ bset I, (wNeg (fldN dP v) : ℤ) * kv (forced A) (bset I) v := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    have := hd v
    have e : 2 * d v - 17 = (wPos (fldN dP v) : ℤ) - wNeg (fldN dP v) := by
      simp only [d, wPos, wNeg]
      rcases (show fldN dP v = 8 ∨ fldN dP v = 9 ∨ fldN dP v = 10 by omega) with h8 | h9 | h10
      · simp [h8]
      · simp [h9]
      · simp [h10]
    rw [e]; ring
  have hkk : ∑ v, kv (forced A) (bset I) v * (kv (forced A) (bset I) v - 1) =
      ∑ v, kv (forced A) (bset I) v * kv (forced A) (bset I) v - ∑ v, kv (forced A) (bset I) v := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => by ring
  have h' := (Nat.cast_lt (α := ℤ)).2 h
  push_cast at h'
  rw [en, eD, eC, e8, eKP, eKN] at h'
  refine f2_reject_sound hT R (forced A) (placed i) (bset I) d (fun v => (fldN cP v : ℤ)) hd'
    (fun v => by simp [hc v]) hirr hsymm hpl hR q ?_
  rw [hkk, hw]
  linarith

end LeapsInBounds.Proofs.BookRamsey4722.Gen
