module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.TabsMask

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable {I : Inst} {tab : Tab} {cfg : Cfg} {s : State}

theorem nodeDead_false (hI : WF I) (htab : TabSound I tab) (hr : Real I cfg) (hf : FactOK I cfg)
    (hext : Extends s cfg) (hd : NodeDead I tab s) : False := by
  obtain ⟨hpair, hcol⟩ := htab cfg hr hf
  rcases hd with ⟨j, hj, hall⟩ | ⟨w, hw⟩ | ⟨i, hi, j, hj, hij, hb⟩ | hsum
  ·
    obtain ⟨i, hi, hb⟩ := hall (cfg.X j) (card_X hI hr j)
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [← hext i hi] at hb
    exact hb (hpair i j hij)
  ·
    obtain ⟨h8, h10, -⟩ := Tabs.col_deg hr w
    have hf' : (cfg.M w).card + (cfg.Yr w).card ∈ ({8, 9, 10} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    obtain ⟨i, hi, hiff⟩ := hw _ hf' _ (hcol w)
    rw [← hext i hi] at hiff
    simp [Cfg.M] at hiff
  ·
    rw [← hext i hi, ← hext j hj] at hb
    exact hb (hpair i j hij)
  ·
    apply hsum
    refine ⟨fun w => (cfg.M w).card, fun w => ?_, ?_⟩
    · obtain ⟨h8, h10, -⟩ := Tabs.col_deg hr w
      exact ⟨_, by simp only [Finset.mem_insert, Finset.mem_singleton]; omega, _, hcol w, rfl⟩
    · have := sum_col_J hI hr univ
      push_cast
      rw [← this]
      rfl

theorem cRR_tv_tv (w v : Fin 11) :
    cRR (graphOf I cfg) (tv w) (tv v) = (cfg.M w ∩ cfg.M v).card + (cfg.Yr w ∩ cfg.Yr v).card := by
  unfold cRR
  rw [sum22, ar_tv_zero, ar_tv_zero]
  simp only [ar_tv_sv, ar_tv_tv, ite_mul_ite, ← Finset.mem_inter, sum_ind10, sum_ind11, mul_zero, zero_add]

theorem col_full (hP : s.P = univ) (hext : Extends s cfg) (w : Fin 11) : s.col w = cfg.M w := by
  ext i; simp [State.col, hP, Cfg.M, hext i (by simp [hP])]

theorem real_mem_D0 (hI : WF I) (htab : TabSound I tab) (hr : Real I cfg) (hf : FactOK I cfg)
    (hP : s.P = univ) (hext : Extends s cfg) (w : Fin 11) : cfg.Yr w ∈ D0 I tab s w := by
  obtain ⟨h8, h10, h4⟩ := Tabs.col_deg hr w
  have hcol := (htab cfg hr hf).2 w
  rw [D0, col_full hP hext]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by simp [Cfg.Yr], by omega, h8, h10, hcol, fun i => ?_⟩
  have hcap := cap_row hI hr i w
  have hX : s.X i = cfg.X i := (hext i (by simp [hP])).symm
  rw [hX]
  have hYX : ((cfg.Yr w \ cfg.X i).card : ℤ) = (cfg.Yr w).card - (cfg.X i ∩ cfg.Yr w).card := by
    rw [Finset.inter_comm, ← Finset.card_sdiff_add_card_inter (cfg.Yr w) (cfg.X i)]; push_cast; ring
  have hMi : i ∈ cfg.M w ↔ w ∈ cfg.X i := by simp [Cfg.M]
  by_cases hm : i ∈ cfg.M w
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
    rw [ite_eq_left_of_eq_true _ _ (eq_true (hMi.1 hm))] at hcap
    rw [Finset.inter_comm (cfg.Yr w), Finset.inter_comm (cfg.M w)]; linarith
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hm (hMi.2 h)))] at hcap
    rw [hYX, Finset.inter_comm (cfg.M w)]; linarith

theorem real_supp (hr : Real I cfg) (hP : s.P = univ) (hext : Extends s cfg) {D : Dom} (w : Fin 11)
    (hD : ∀ v, cfg.Yr v ∈ D v) (hu : Unsupp I s D w (cfg.Yr w)) : False := by
  obtain ⟨v, hvw, hall⟩ := hu
  have h := hall (cfg.Yr v) (hD v)
  rw [col_full hP hext, col_full hP hext] at h
  have hsym : w ∈ cfg.Yr v ↔ v ∈ cfg.Yr w := by
    simp only [Cfg.Yr, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun e => h1 e.symm, h3, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨fun e => h1 e.symm, h3, h2⟩
  have hc := cRR_tv_tv (I := I) (cfg := cfg) w v
  have hne : tv w ≠ tv v := fun e => hvw (tv_inj.1 e).symm
  rcases h with h | h
  · exact (by tauto : ¬ ((w ∈ cfg.Yr v ↔ v ∉ cfg.Yr w))) h
  · by_cases hv : v ∈ cfg.Yr w
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at h
      have := codeg_red hr.1 hne ((adj_tv_tv w v).2 hv)
      rw [Finset.inter_comm (cfg.Yr v)] at h
      linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at h
      have := codeg_blue hr.1 hne (fun a => hv ((adj_tv_tv w v).1 a))
      rw [degR_tv, degR_tv] at this
      have hYX : ((cfg.Yr v \ cfg.Yr w).card : ℤ) = (cfg.Yr v).card - (cfg.Yr w ∩ cfg.Yr v).card := by
        rw [Finset.inter_comm, ← Finset.card_sdiff_add_card_inter (cfg.Yr v) (cfg.Yr w)]; push_cast; ring
      rw [hYX] at h
      linarith

theorem sclosed_false (hr : Real I cfg) (hP : s.P = univ) (hext : Extends s cfg) {D : Dom}
    (hc : SClosed I s D) (hD : ∀ v, cfg.Yr v ∈ D v) : False := by
  induction hc with
  | empty D w h => have := hD w; rw [h] at this; exact absurd this (Finset.notMem_empty _)
  | del D w Y hY hu _ ih =>
    by_cases hYr : Y = cfg.Yr w
    · subst hYr; exact real_supp hr hP hext w hD hu
    · apply ih
      intro v
      by_cases hv : v = w
      · subst hv; simp only [Function.update_self]; exact Finset.mem_erase.2 ⟨fun e => hYr e.symm, hD v⟩
      · rw [Function.update_of_ne hv]; exact hD v
  | split D w _ ih =>
    apply ih (cfg.Yr w) (hD w)
    intro v
    by_cases hv : v = w
    · subst hv; simp
    · rw [Function.update_of_ne hv]; exact hD v

theorem stars_false (hI : WF I) (htab : TabSound I tab) (hr : Real I cfg) (hf : FactOK I cfg)
    (hP : s.P = univ) (hext : Extends s cfg) (hc : SClosed I s (D0 I tab s)) : False :=
  sclosed_false hr hP hext hc (real_mem_D0 hI htab hr hf hP hext)

end LeapsInBounds.Proofs.BookRamsey4722.Ten
