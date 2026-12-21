module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Bits
public import LeapsInBounds.Proofs.BookRamsey4722.No9BitsWit

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Star

open Finset Rows

def cnt11 (x : ℕ) : ℕ := ((List.range 11).map fun t => (x.testBit t).toNat).sum

theorem cPS_len : cPS.length = 11 := by decide

theorem cPS_all : (List.range 11).all (fun k => (List.range 2048).all fun y =>
    (getL cPS k).testBit y == y.testBit k) = true := by decide +kernel

theorem cPS_bit {k y : ℕ} (hk : k < 11) (hy : y < 2048) : (getL cPS k).testBit y = y.testBit k := by
  have := List.all_eq_true.1 (List.all_eq_true.1 cPS_all k (List.mem_range.2 hk)) y (List.mem_range.2 hy)
  simpa using this

theorem cU_all : (List.range 2048).all (fun y => cU.testBit y) = true := by decide +kernel

theorem cU_bit {y : ℕ} (hy : y < 2048) : cU.testBit y = true :=
  List.all_eq_true.1 cU_all y (List.mem_range.2 hy)

theorem cPOPT_all : (List.range 2048).all (fun v => Nat.beq (Nat.land (Nat.shiftRight cPOPT (Nat.mul 4 v)) 15)
    (cnt11 v)) = true := by decide +kernel

structure DOK (d : Dat) : Prop where
  hU : d.U = cU
  hPS : d.PS = cPS
  hPOPT : d.POPT = cPOPT
  hFULL : d.FULL = 2047

theorem mkDat_ok (adj deg : List ℕ) (LO HI ok8 ok9 ok10 : ℕ) (auts : List (List ℕ)) (cap : ℕ) :
    DOK (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) := ⟨rfl, rfl, rfl, rfl⟩

theorem mkDatX_ok (adj deg : List ℕ) (LO HI ok8 ok9 ok10 : ℕ) (auts : List (List ℕ)) (cap : ℕ)
    (sx sn : List (ℕ × ℕ)) : DOK (mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn) := ⟨rfl, rfl, rfl, rfl⟩

variable {d : Dat} (hd : DOK d)
include hd

theorem popT_eq {v : ℕ} (hv : v < 2048) : popT d v = cnt11 v := by
  have := List.all_eq_true.1 cPOPT_all v (List.mem_range.2 hv)
  rw [popT, hd.hPOPT]; exact Nat.eq_of_beq_eq_true this

theorem U_bit {y : ℕ} (hy : y < 2048) : d.U.testBit y = true := by rw [hd.hU]; exact cU_bit hy

theorem PS_bit {k y : ℕ} (hk : k < 11) (hy : y < 2048) : (getL d.PS k).testBit y = y.testBit k := by
  rw [hd.hPS]; exact cPS_bit hk hy

omit hd in
theorem cntN_eq (Ps : List ℕ) (x b : ℕ) :
    cntN Ps x b = ((List.range Ps.length).map fun k => (x.testBit k && (getL Ps k).testBit b).toNat).sum := by
  induction Ps generalizing x with
  | nil => simp [cntN]
  | cons P Ps ih =>
    rw [cntN, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    · simp only [getL]; cases x.testBit 0 <;> cases P.testBit b <;> rfl
    · congr 1
      apply List.map_congr_left
      intro k _
      simp [Function.comp, getL, Nat.testBit_shiftRight, Nat.add_comm]

omit hd in
theorem cnt11_sum (x : ℕ) : cnt11 x = ∑ t ∈ range 11, (x.testBit t).toNat := by
  rw [cnt11]; exact No9.rsum_eq 11 _

omit hd in
theorem cnt11_le (x : ℕ) : cnt11 x ≤ 11 := by
  rw [cnt11_sum]
  calc ∑ t ∈ range 11, (x.testBit t).toNat ≤ ∑ _t ∈ range 11, 1 := sum_le_sum fun t _ => Bool.toNat_le _
    _ = 11 := by simp

theorem pv_cnt (x : ℕ) {y : ℕ} (hy : y < 2048) : pv (cnt d x) y = cnt11 (x &&& y) := by
  have e : cntN d.PS x y = cnt11 (x &&& y) := by
    rw [cntN_eq, hd.hPS, cPS_len, cnt11]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [cPS_bit (List.mem_range.1 hk) hy, Nat.testBit_land]
  rw [cnt, pv_cntL_zero _ _ _ (by rw [e]; have := cnt11_le (x &&& y); omega), e]

omit hd in
theorem cnt11_msk11 (A B : Finset (Fin 11)) : cnt11 (No9.msk A &&& No9.msk B) = (A ∩ B).card := by
  rw [cnt11_sum, No9.card_inter_fin]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.testBit_land]

omit hd in
theorem cnt11_msk10 (A B : Finset (Fin 10)) : cnt11 (No9.msk A &&& No9.msk B) = (A ∩ B).card := by
  rw [cnt11_sum, Finset.sum_range_succ, No9.card_inter_fin]
  have h10 : (No9.msk A &&& No9.msk B).testBit 10 = false := by
    rw [Nat.testBit_land, No9.msk_bit_ge A (le_refl 10), Bool.false_and]
  rw [h10, Bool.toNat_false, Nat.add_zero]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.testBit_land]

omit hd in
theorem cnt11_card11 (A : Finset (Fin 11)) : cnt11 (No9.msk A) = A.card := by
  have := cnt11_msk11 A A; rwa [Nat.and_self, inter_self] at this

omit hd in
theorem cnt11_card10 (A : Finset (Fin 10)) : cnt11 (No9.msk A) = A.card := by
  have := cnt11_msk10 A A; rwa [Nat.and_self, inter_self] at this

omit hd in
theorem msk_lt11 (A : Finset (Fin 11)) : No9.msk A < 2048 := No9.msk_lt A

omit hd in
theorem msk_lt10 (A : Finset (Fin 10)) : No9.msk A < 2048 := lt_of_lt_of_le (No9.msk_lt A) (by norm_num)

omit hd in
theorem bit_msk (A : Finset (Fin 11)) (v : Fin 11) : bit (No9.msk A) v = decide (v ∈ A) := by
  rw [bit_eq, No9.msk_bit]

omit hd in

theorem xor_msk (A : Finset (Fin 11)) : (2047 ^^^ No9.msk A) = No9.msk (univ \ A) := by
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 11
  · obtain ⟨T, rfl⟩ : ∃ T : Fin 11, (T : ℕ) = t := ⟨⟨t, ht⟩, rfl⟩
    rw [Nat.testBit_xor, No9.msk_bit, No9.msk_bit,
      show (2047 : ℕ).testBit T = true from Nat.testBit_two_pow_sub_one 11 T ▸ by simp [T.isLt]]
    simp
  · rw [Nat.testBit_xor, No9.msk_bit_ge _ (by omega), No9.msk_bit_ge _ (by omega),
      show (2047 : ℕ).testBit t = false from by
        rw [show (2047 : ℕ) = 2 ^ 11 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp; omega]
    rfl

theorem pv_cnt_msk (Y Z : Finset (Fin 11)) : pv (cnt d (No9.msk Y)) (No9.msk Z) = (Y ∩ Z).card := by
  rw [pv_cnt hd _ (msk_lt11 Z), cnt11_msk11]

theorem pv_cntc_msk (Y Z : Finset (Fin 11)) :
    pv (cnt d (d.FULL ^^^ No9.msk Y)) (No9.msk Z) = (Z \ Y).card := by
  rw [hd.hFULL, xor_msk, pv_cnt hd _ (msk_lt11 Z), cnt11_msk11]
  congr 1; ext; simp [and_comm]

theorem popT_msk11 (A : Finset (Fin 11)) : popT d (No9.msk A) = A.card := by
  rw [popT_eq hd (msk_lt11 A), cnt11_card11]

theorem popT_msk10 (A : Finset (Fin 10)) : popT d (No9.msk A) = A.card := by
  rw [popT_eq hd (msk_lt10 A), cnt11_card10]

theorem popT_and10 (A B : Finset (Fin 10)) : popT d (No9.msk A &&& No9.msk B) = (A ∩ B).card := by
  have : (No9.msk A &&& No9.msk B) < 2048 := lt_of_le_of_lt Nat.and_le_left (msk_lt10 A)
  rw [popT_eq hd this, cnt11_msk10]

theorem PS_msk {k : Fin 11} (Z : Finset (Fin 11)) : (getL d.PS k).testBit (No9.msk Z) = decide (k ∈ Z) := by
  rw [PS_bit hd k.isLt (msk_lt11 Z), No9.msk_bit]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Star
