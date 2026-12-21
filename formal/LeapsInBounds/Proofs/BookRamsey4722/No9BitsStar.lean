module

public import LeapsInBounds.Proofs.BookRamsey4722.No9BitsRun

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9

open Finset No9B

theorem getN_map_range (f : ℕ → ℕ) {n k : ℕ} (hk : k < n) : getN ((List.range n).map f) k = f k := by
  rw [getN_eq]; simp [List.getD_eq_getElem?_getD, hk]

theorem msk_fin9 (S : Finset (Fin 9)) : msk S = ∑ i : Fin 9, if i ∈ S then 2 ^ (i : ℕ) else 0 := by
  rw [msk, Finset.sum_map, Finset.sum_ite_mem, univ_inter]; rfl

theorem cnt_val' (x : ℕ) {y : ℕ} (hy : y < 4096) : No9B.val (cntL mkCst.Ps x ⟨0, 0, 0, 0⟩) y = pc x y :=
  cnt_val x hy

variable (W : Wit9)

theorem colm_bxs (w : Fin 12) : colm (bxs W 9) w = msk (W.col w) := by
  rw [colm, foldl_add (fun i => Nat.mul (cond (tb (getN (bxs W 9) i) w) 1 0) (Nat.shiftLeft 1 i)), zero_add]
  refine (rsum_eq 9 _).trans ?_
  rw [Finset.sum_range, msk_fin9]
  refine sum_congr rfl fun i _ => ?_
  rw [getN_bxs W i.isLt i.isLt, tb_eq, msk_bit, sl, Fin.eta]
  by_cases h : w ∈ W.X i <;> simp [h, Wit9.mem_col]

def bcms : List ℕ := (List.range 12).map (colm (bxs W 9))

theorem getN_bcms (w : Fin 12) : getN (bcms W) w = msk (W.col w) := by
  rw [bcms, getN_map_range _ w.isLt, colm_bxs]

variable (ams : List ℕ) (hams : ams = (List.range 9).map fun i => if h : i < 9 then msk (W.A ⟨i, h⟩) else 0)

def bdoms : List ℕ := (List.range 12).map (domS mkCst (bcms W) ams (bxs W 9) (bqs W 9))

include hams in
theorem zip_mem (e : (ℕ × Pl) × ℕ) (he : e ∈ List.zip (List.zip (bxs W 9) (bqs W 9)) ams) :
    ∃ r : Fin 9, e = ((msk (W.X r), cntL PSc (msk (W.X r)) Z), msk (W.A r)) := by
  simp only [bqs, bxs, hams, List.map_map, List.zip_map', List.mem_map, List.mem_range] at he
  obtain ⟨r, hr, rfl⟩ := he
  exact ⟨⟨r, hr⟩, by simp [hr]⟩

include hams in
theorem star_memB (w : Fin 12) :
    (domS mkCst (bcms W) ams (bxs W 9) (bqs W 9) w).testBit (msk (W.Y w)) = true := by
  have hy : msk (W.Y w) < 4096 := msk_lt _
  rw [domS_bit]
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkCst_Ws, Ws_bit (by omega) hy, pc_full, W.hYcard]; rfl
  · rw [P_bit w.isLt hy, msk_bit]; simpa using W.hYirr w
  · intro v hv
    have hv' := List.mem_range.1 hv
    obtain ⟨V, rfl⟩ : ∃ V : Fin 12, (V : ℕ) = v := ⟨⟨v, hv'⟩, rfl⟩
    rw [Bool.or_eq_true]
    by_cases hb : (!(Nat.beq (V : ℕ) w) && Nat.ble 4 (pc9 mkCst (Nat.land (getN (bcms W) w) (getN (bcms W) V)))) = true
    · right
      rw [P_bit hv' hy, msk_bit]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      obtain ⟨h1, h2⟩ := hb
      have hne : w ≠ V := fun e => by subst e; rw [Nat.beq_refl] at h1; exact Bool.noConfusion h1
      rw [getN_bcms, getN_bcms, pc9_msk] at h2
      have h3 := W.hTT w V hne
      have h4 := Nat.le_of_ble_eq_true h2
      simp only [Wit9.col] at h4
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hV
      rw [ite_eq_left hV] at h3
      omega
    · left; exact not_true_of_ne hb
  · intro e he
    obtain ⟨r, rfl⟩ := zip_mem W ams hams e he
    simp only
    rw [mkCst_U, leS_bit hU _ _ hy, cnt_val _ hy, pc_msk, tb_eq, msk_bit, getN_bcms, pc9_msk]
    have h1 := W.hST r w
    simp only [Wit9.col]
    by_cases hw : w ∈ W.X r
    · rw [ite_eq_left hw] at h1
      simp only [hw, decide_true, Bool.cond_true, Nat.sub_eq, decide_eq_true_eq]; omega
    · rw [ite_eq_right hw] at h1
      simp only [hw, decide_false, Bool.cond_false, Nat.sub_eq, decide_eq_true_eq]; omega

include hams in
theorem supp_true (w : Fin 12) : suppS mkCst (bcms W) (bdoms W ams) w (msk (W.Y w)) = true := by
  unfold suppS
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  intro v hv
  have hv' := List.mem_range.1 hv
  obtain ⟨V, rfl⟩ : ∃ V : Fin 12, (V : ℕ) = v := ⟨⟨v, hv'⟩, rfl⟩
  by_cases hvw : V = w
  · left; subst hvw; exact Nat.beq_refl _
  right
  have hne : w ≠ V := fun e => hvw e.symm
  have h3 := W.hTT w V hne
  have hyv : msk (W.Y V) < 4096 := msk_lt _
  have hsym : V ∈ W.Y w ↔ w ∈ W.Y V := W.hYsymm w V
  rw [getN_bcms, getN_bcms, pc9_msk, tb_eq, msk_bit]
  simp only [Wit9.col] at h3 ⊢
  refine ⟨?_, not_true_of_ne fun e => ne_zero_of_bit (y := msk (W.Y V)) ?_ (Nat.eq_of_beq_eq_true e)⟩
  · apply Nat.ble_eq_true_of_le
    by_cases hV : V ∈ W.Y w
    · rw [ite_eq_left hV] at h3; simp only [hV, decide_true, Bool.cond_true, Nat.add_eq]; omega
    · rw [ite_eq_right hV] at h3; simp only [hV, decide_false, Bool.cond_false, Nat.add_eq]; omega
  · rw [land_bit, land_bit, bdoms, getN_map_range _ V.isLt, star_memB W ams hams V, Bool.true_and, mkCst_U,
      leS_bit hU _ _ hyv, cnt_val' _ hyv, pc_msk]
    by_cases hV : V ∈ W.Y w
    · rw [ite_eq_left hV] at h3
      simp only [hV, decide_true, Bool.cond_true, Nat.add_eq, Nat.sub_eq, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, by omega⟩
      rw [mkCst_Ps, Ps_get w.isLt, pset_bit, msk_bit]; simpa [hyv] using hsym.1 hV
    · rw [ite_eq_right hV] at h3
      simp only [hV, decide_false, Bool.cond_false, Nat.add_eq, Nat.sub_eq, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨?_, by omega⟩
      rw [← mkCst_U, P_bit w.isLt hyv, msk_bit]; simpa using fun h => hV (hsym.2 h)

set_option exponentiation.threshold 5000 in
include hams in
theorem starsS_true : starsS mkCst ams (bxs W 9) (bqs W 9) = true := by
  show (((List.range 12).all fun w => !(Nat.beq (getN (bdoms W ams) w) 0)) &&
    (List.range 12).all fun w => anyL (suppS mkCst (bcms W) (bdoms W ams) w) 4096 (getN (bdoms W ams) w)) = true
  have gd : ∀ w : Fin 12, getN (bdoms W ams) w = domS mkCst (bcms W) ams (bxs W 9) (bqs W 9) w :=
    fun w => getN_map_range _ w.isLt
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨P, rfl⟩ : ∃ P : Fin 12, (P : ℕ) = w := ⟨⟨w, List.mem_range.1 hw⟩, rfl⟩
    rw [gd]
    exact not_true_of_ne fun e => ne_zero_of_bit (star_memB W ams hams P) (Nat.eq_of_beq_eq_true e)
  · obtain ⟨P, rfl⟩ : ∃ P : Fin 12, (P : ℕ) = w := ⟨⟨w, List.mem_range.1 hw⟩, rfl⟩
    have hlt : getN (bdoms W ams) P < 2 ^ 4096 := by
      rw [gd]
      exact Nat.lt_pow_two_of_testBit _ fun y hy => by rw [domS_bit, mkCst_Ws, WSc_hi (by omega) hy]; rfl
    exact anyL_complete _ 4096 _ hlt hlt _ (by rw [gd]; exact star_memB W ams hams P) (supp_true W ams hams P)

variable (cs : List ℕ) (Kt : List (List ℕ))
  (hcs : ∀ i : Fin 9, getN cs i = (W.X i).card)
  (hKt : ∀ i : Fin 9, (Kt.getD i []).take i =
    (List.range i).map fun r => if h : r < 9 then (W.X i ∩ W.X ⟨r, h⟩).card else 0)
  (hsort : ∀ (i : Fin 9) (w w' : Fin 12), (w' : ℕ) = w + 1 → (∀ r : Fin 9, r < i → (w ∈ W.X r ↔ w' ∈ W.X r)) →
    w' ∈ W.X i → w ∈ W.X i)

include hams hcs hKt hsort in

theorem rs_wit : rs mkCst cs Kt ams 9 0 [] [] (List.replicate 12 0) = true := by
  have := rs_true W cs Kt ams hcs hKt hsort (starsS_true W ams hams) 9 0 rfl
  rwa [bcnt_zero] at this

end LeapsInBounds.Proofs.BookRamsey4722.No9
