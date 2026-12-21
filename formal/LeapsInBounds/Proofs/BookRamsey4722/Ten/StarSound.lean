module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.StarLoop
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.StarCert

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Star

open Finset Rows

theorem getL_eq : ∀ (l : List ℕ) (n : ℕ), getL l n = l.getD n 0
  | [], _ => by simp [getL]
  | _ :: _, 0 => rfl
  | _ :: as, n + 1 => by simp [getL, getL_eq as n]

theorem getL_map_range (f : ℕ → ℕ) {n k : ℕ} (hk : k < n) : getL ((List.range n).map f) k = f k := by
  rw [getL_eq]; simp [List.getD_eq_getElem?_getD, hk]

theorem setL_get (l : List ℕ) (w x : ℕ) {u : ℕ} (hu : u < 11) :
    getL (setL l w x) u = if u = w then x else getL l u := by
  rw [setL, getL_map_range _ hu]
  by_cases h : u = w
  · subst h; simp [Nat.beq_refl]
  · have hb : Nat.beq u w = false := Bool.eq_false_iff.2 fun e => h (Nat.eq_of_beq_eq_true e)
    simp [hb, h]

theorem setL_len (l : List ℕ) (w x : ℕ) : (setL l w x).length = 11 := by simp [setL]

theorem andL_len : ∀ (a b : List ℕ), (andL a b).length = min a.length b.length
  | [], _ => by simp [andL]
  | _ :: _, [] => by simp [andL]
  | _ :: as, _ :: bs => by rw [andL, List.length_cons, andL_len as bs]; simp [Nat.min_def]; split_ifs <;> omega

theorem andL_get : ∀ (a b : List ℕ) (k : ℕ), k < a.length → k < b.length →
    getL (andL a b) k = Nat.land (getL a k) (getL b k)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: as, _ :: bs, k + 1, h1, h2 => andL_get as bs k (by simpa using h1) (by simpa using h2)

def domOf (Ds : List ℕ) : Dom := fun w => univ.filter fun Y => (getL Ds w).testBit (No9.msk Y) = true

theorem mem_domOf {Ds : List ℕ} {w : Fin 11} {Y : Finset (Fin 11)} :
    Y ∈ domOf Ds w ↔ (getL Ds w).testBit (No9.msk Y) = true := by simp [domOf]

theorem msk_inj {n : ℕ} {A B : Finset (Fin n)} (h : No9.msk A = No9.msk B) : A = B := by
  ext k; have := No9.msk_bit A k; rw [h, No9.msk_bit] at this; simpa using this.symm

def NoSup (s : State) (w v : Fin 11) (Y Z : Finset (Fin 11)) : Prop :=
  (w ∈ Z ↔ v ∉ Y) ∨
    (if v ∈ Y then ((Z ∩ Y).card : ℤ) + (s.col w ∩ s.col v).card > 3
     else ((Z \ Y).card : ℤ) < 14 - (s.col w).card - (s.col v).card - Y.card + (s.col w ∩ s.col v).card)

theorem unsupp_of (I : Inst) (s : State) (D : Dom) (w v : Fin 11) (hv : v ≠ w) (Y : Finset (Fin 11))
    (h : ∀ Z ∈ D v, NoSup s w v Y Z) : Unsupp I s D w Y := ⟨v, hv, h⟩

section Sem

variable {d : Dat} (hd : DOK d) (s : State) (cols : List ℕ) (hcols : ∀ u : Fin 11, getL cols u = No9.msk (s.col u))
include hd hcols

def zq (d : Dat) (z : ℕ) : ZQ := ⟨z, popT d z, cnt d z, cnt d (d.FULL ^^^ z)⟩

theorem tz_false (w v : Fin 11) (Y Z : Finset (Fin 11))
    (h : (Tz d (getL d.PS v) (zq d (No9.msk Z)) w
      (popT d (Nat.land (getL cols w) (getL cols v)), popT d (getL cols w) + popT d (getL cols v))).testBit
        (No9.msk Y) = false) : NoSup s w v Y Z := by
  have hm := popT_and10 hd (s.col w) (s.col v)
  have ha := popT_msk10 hd (s.col w)
  have hb := popT_msk10 hd (s.col v)
  have hz := popT_msk11 hd Z
  have hq := pv_cnt_msk hd Z Y
  have hqc := pv_cntc_msk hd Z Y
  have hU := U_bit hd (msk_lt11 Y)
  have hP := PS_msk hd (k := v) Y
  rw [hcols, hcols] at h
  simp only [Tz, zq, bit_msk, land_eq, xor_eq, Nat.sub_eq, Nat.add_eq] at h
  have e1 := Finset.card_sdiff_add_card_inter Z Y
  have e2 := Finset.card_sdiff_add_card_inter Y Z
  rw [inter_comm Y Z] at e2
  unfold NoSup
  by_cases hwZ : w ∈ Z
  · simp only [hwZ, decide_true, Bool.cond_true] at h
    by_cases hvY : v ∈ Y
    · right; rw [ite_eq_left hvY]
      cases hle : Nat.ble (popT d (No9.msk (s.col w) &&& No9.msk (s.col v))) 3
      · rw [hm] at hle
        have := Nat.not_le.1 (fun h' => by rw [Nat.ble_eq_true_of_le h'] at hle; exact Bool.noConfusion hle)
        omega
      · rw [hle, Bool.cond_true, Nat.testBit_land, hP, decide_eq_true hvY, Bool.true_and,
          testBit_rng _ _ _ _ _ hU, hq, hm] at h
        simp at h; omega
    · left; simp [hwZ, hvY]
  · simp only [hwZ, decide_false, Bool.cond_false] at h
    rw [Nat.testBit_land, Nat.testBit_xor, hU, hP, testBit_ge _ _ _ _ hU, hqc, hz, ha, hb, hm] at h
    by_cases hvY : v ∈ Y
    · left; simp [hwZ, hvY]
    · right; rw [ite_eq_right hvY]
      simp [hvY] at h
      omega

theorem supV_false (Ds : List ℕ) (w v : Fin 11) (Y : Finset (Fin 11))
    (h : supV d Ds cols w (No9.msk Y) (cnt d (No9.msk Y)) (cnt d (d.FULL ^^^ No9.msk Y)) v = false) :
    v ≠ w ∧ ∀ Z : Finset (Fin 11), (getL Ds v).testBit (No9.msk Z) = true → NoSup s w v Y Z := by
  simp only [supV, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun e => by rw [e] at h1; simp [Nat.beq_refl] at h1, fun Z hZ => ?_⟩
  have h0 := congrArg (fun x => Nat.testBit x (No9.msk Z)) (Nat.eq_of_beq_eq_true h2)
  simp only [Nat.zero_testBit] at h0
  have hm := popT_and10 hd (s.col w) (s.col v)
  have ha := popT_msk10 hd (s.col w)
  have hb := popT_msk10 hd (s.col v)
  have hy := popT_msk11 hd Y
  have hq := pv_cnt_msk hd Y Z
  have hqc := pv_cntc_msk hd Y Z
  have hU := U_bit hd (msk_lt11 Z)
  have hP := PS_msk hd (k := w) Z
  rw [hcols, hcols] at h0
  simp only [bit_msk, land_eq, xor_eq, Nat.sub_eq, Nat.add_eq] at h0
  have e1 := Finset.card_sdiff_add_card_inter Z Y
  have e2 := Finset.card_sdiff_add_card_inter Y Z
  rw [inter_comm Y Z] at e2
  unfold NoSup
  by_cases hvY : v ∈ Y
  · simp only [hvY, decide_true, Bool.cond_true] at h0
    by_cases hwZ : w ∈ Z
    · right; rw [ite_eq_left hvY]
      cases hle : Nat.ble (popT d (No9.msk (s.col w) &&& No9.msk (s.col v))) 3
      · rw [hm] at hle
        have := Nat.not_le.1 (fun h' => by rw [Nat.ble_eq_true_of_le h'] at hle; exact Bool.noConfusion hle)
        omega
      · rw [hle, Bool.cond_true, Nat.testBit_land, Nat.testBit_land, hZ, hP, decide_eq_true hwZ,
          testBit_rng _ _ _ _ _ hU, hq, hm] at h0
        simp at h0
        have e3 : (Y ∩ Z).card = (Z ∩ Y).card := by rw [inter_comm]
        omega
    · left; simp [hwZ, hvY]
  · simp only [hvY, decide_false, Bool.cond_false] at h0
    rw [Nat.testBit_land, Nat.testBit_land, Nat.testBit_xor, hZ, hU, hP, testBit_ge _ _ _ _ hU, hqc, hy, ha, hb,
      hm] at h0
    by_cases hwZ : w ∈ Z
    · left; simp [hwZ, hvY]
    · right; rw [ite_eq_right hvY]
      simp [hwZ] at h0
      omega

end Sem

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Star
