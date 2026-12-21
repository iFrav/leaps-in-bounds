module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.PairBound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable {I : Inst} {cfg : Cfg}

theorem adj_tv_sv (w : Fin 11) (i : Fin 10) : (graphOf I cfg).Adj (tv w) (sv i) ↔ w ∈ cfg.X i := by
  rw [(graphOf I cfg).adj_comm, adj_sv_tv]

theorem adj_tv_tv (w v : Fin 11) : (graphOf I cfg).Adj (tv w) (tv v) ↔ v ∈ cfg.Yr w := by
  rw [adj_iff, part_tv, part_tv]
  simp only [rel, decide_eq_true_eq, ne_eq, tv_inj, Cfg.Yr, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun h => h1 h.symm, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨fun h => h1 h.symm, h2, h3⟩

theorem ar_tv_zero (w : Fin 11) : ar (graphOf I cfg) (tv w) 0 = 0 := by rw [ar_symm, ar_zero_tv]
theorem ar_tv_sv (w : Fin 11) (i : Fin 10) :
    ar (graphOf I cfg) (tv w) (sv i) = if i ∈ cfg.M w then 1 else 0 := by
  simp [ar, adj_tv_sv, Cfg.M]
theorem ar_tv_tv (w v : Fin 11) : ar (graphOf I cfg) (tv w) (tv v) = if v ∈ cfg.Yr w then 1 else 0 := by
  simp [ar, adj_tv_tv]

theorem degR_tv (w : Fin 11) : degR (graphOf I cfg) (tv w) = (cfg.M w).card + (cfg.Yr w).card := by
  unfold degR
  rw [sum22, ar_tv_zero]
  simp only [ar_tv_sv, ar_tv_tv, sum_ind10, sum_ind11, zero_add]

theorem cRR_sv_tv (hI : WF I) (i : Fin 10) (w : Fin 11) :
    cRR (graphOf I cfg) (sv i) (tv w) = (I.H i ∩ cfg.M w).card + (cfg.X i ∩ cfg.Yr w).card := by
  unfold cRR
  rw [sum22, ar_sv_zero, ar_tv_zero]
  simp only [ar_sv_sv hI, ar_sv_tv, ar_tv_sv, ar_tv_tv, ite_mul_ite, ← Finset.mem_inter, sum_ind10, sum_ind11]
  ring

theorem cap_row (hI : WF I) (hr : Real I cfg) (i : Fin 10) (w : Fin 11) :
    ((I.H i ∩ cfg.M w).card : ℤ) + (cfg.X i ∩ cfg.Yr w).card ≤
      if w ∈ cfg.X i then 3 else (I.d i : ℤ) + ((cfg.M w).card + (cfg.Yr w).card) - 14 := by
  have ne : sv i ≠ tv w := sv_ne_tv i w
  rw [← cRR_sv_tv hI]
  split_ifs with h
  · exact codeg_red hr.1 ne ((adj_sv_tv i w).2 h)
  · have := codeg_blue hr.1 ne (fun a => h ((adj_sv_tv i w).1 a))
    rw [hr.2.2 i, degR_tv] at this
    exact this

def zJ (cfg : Cfg) (J : Finset (Fin 10)) (v : Fin 11) : ℕ := (J.filter (v ∈ cfg.X ·)).card

theorem sum_zJ_sub (J : Finset (Fin 10)) (Q : Finset (Fin 11)) :
    ∑ v ∈ Q, (zJ cfg J v : ℤ) = ∑ a ∈ J, ((cfg.X a ∩ Q).card : ℤ) := by
  have e : ∀ v, (zJ cfg J v : ℤ) = ∑ a ∈ J, if v ∈ cfg.X a then (1 : ℤ) else 0 := by
    intro v; rw [zJ, Finset.sum_boole]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_boole]
  congr 2; ext v; simp [and_comm]

theorem sum_pairs_le (hI : WF I) (hr : Real I cfg) (J : Finset (Fin 10)) :
    ∑ v : Fin 11, (zJ cfg J v : ℤ) * (zJ cfg J v - 1) ≤ ∑ p ∈ J.offDiag, I.B p.1 p.2 := by
  have := sum_offDiag_inter (cfg := cfg) J
  simp only [zJ]
  rw [← this]
  exact Finset.sum_le_sum fun p hp => inter_le_B hI hr (Finset.mem_offDiag.1 hp).2.2

theorem prod_consec_nonneg (a : ℤ) : 0 ≤ a * (a - 1) := by
  rcases le_or_gt a 0 with h | h
  · nlinarith
  · nlinarith

theorem col4 (hI : WF I) (hr : Real I cfg) (J : Finset (Fin 10)) (w : Fin 11) (k : ℤ) :
    ((zJ cfg J w : ℤ) - k) * ((zJ cfg J w : ℤ) - k - 1) ≤
      ∑ p ∈ J.offDiag, I.B p.1 p.2 - 2 * k * ∑ a ∈ J, I.c a + 11 * k * (k + 1) := by
  have hs := sum_pairs_le hI hr J
  have hc : ∑ v : Fin 11, (zJ cfg J v : ℤ) = ∑ a ∈ J, I.c a := by
    rw [← sum_col_J hI hr J]; rfl
  have hall : ∑ v : Fin 11, ((zJ cfg J v : ℤ) - k) * ((zJ cfg J v : ℤ) - k - 1) =
      ∑ v : Fin 11, (zJ cfg J v : ℤ) * (zJ cfg J v - 1) - 2 * k * ∑ v : Fin 11, (zJ cfg J v : ℤ) +
        11 * k * (k + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have : (11 : ℤ) * k * (k + 1) = ∑ _v : Fin 11, k * (k + 1) := by simp; ring
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hone := Finset.single_le_sum (f := fun v : Fin 11 => ((zJ cfg J v : ℤ) - k) * ((zJ cfg J v : ℤ) - k - 1))
    (fun v _ => by have := prod_consec_nonneg ((zJ cfg J v : ℤ) - k); linarith) (Finset.mem_univ w)
  beta_reduce at hone
  rw [hc] at hall
  linarith

theorem bin_bound (J : Finset (Fin 10)) (Q : Finset (Fin 11)) (k : ℤ) :
    2 * k * ∑ v ∈ Q, (zJ cfg J v : ℤ) - Q.card * (k * (k + 1)) ≤ ∑ v ∈ Q, (zJ cfg J v : ℤ) * (zJ cfg J v - 1) := by
  rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun v _ => consec _ k

theorem two_bins (hI : WF I) (hr : Real I cfg) (J : Finset (Fin 10)) (w : Fin 11) (k1 k2 : ℤ) :
    (zJ cfg J w : ℤ) * (zJ cfg J w - 1) +
      (2 * k1 * ∑ a ∈ J, ((cfg.X a ∩ cfg.Yr w).card : ℤ) - (cfg.Yr w).card * (k1 * (k1 + 1))) +
      (2 * k2 * ((∑ a ∈ J, I.c a) - zJ cfg J w - ∑ a ∈ J, ((cfg.X a ∩ cfg.Yr w).card : ℤ)) -
        (10 - (cfg.Yr w).card : ℤ) * (k2 * (k2 + 1))) ≤ ∑ p ∈ J.offDiag, I.B p.1 p.2 := by
  set Y := cfg.Yr w
  set R := (univ.erase w) \ Y
  have hwY : w ∉ Y := by simp [Y, Cfg.Yr]
  have hYsub : Y ⊆ univ.erase w := fun v hv => Finset.mem_erase.2 ⟨fun h => hwY (h ▸ hv), Finset.mem_univ v⟩
  have hRc : (R.card : ℤ) = 10 - Y.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hYsub
    have h10 : (univ.erase w).card = 10 := by simp
    rw [h10] at h1
    have : R.card + Y.card = 10 := h1
    omega

  have hsplit : ∀ F : Fin 11 → ℤ, ∑ v, F v = F w + ∑ v ∈ Y, F v + ∑ v ∈ R, F v := by
    intro F
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w), add_assoc, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hYsub]
  have hY := sum_zJ_sub (cfg := cfg) J Y
  have hall : ∑ v : Fin 11, (zJ cfg J v : ℤ) = ∑ a ∈ J, I.c a := by rw [← sum_col_J hI hr J]; rfl
  have hR : ∑ v ∈ R, (zJ cfg J v : ℤ) = (∑ a ∈ J, I.c a) - zJ cfg J w - ∑ a ∈ J, ((cfg.X a ∩ Y).card : ℤ) := by
    have := hsplit (fun v => (zJ cfg J v : ℤ)); beta_reduce at this; linarith
  have b1 := bin_bound (cfg := cfg) J Y k1
  have b2 := bin_bound (cfg := cfg) J R k2
  rw [hY] at b1
  rw [hR, hRc] at b2
  have hs := sum_pairs_le hI hr J
  rw [hsplit (fun v => (zJ cfg J v : ℤ) * (zJ cfg J v - 1))] at hs
  linarith

end LeapsInBounds.Proofs.BookRamsey4722.Ten
