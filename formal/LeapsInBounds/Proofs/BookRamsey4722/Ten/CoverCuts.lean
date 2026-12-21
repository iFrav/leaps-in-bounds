module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.MaskBound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable {I : Inst} {cfg : Cfg}

theorem cut3 (hI : WF I) (hr : Real I cfg) {i j : Fin 10} (hij : i ≠ j) (hn : j ∉ I.H i) :
    2 + (I.H i ∩ I.H j).card ≤ I.h i + I.h j := by
  have h1 := inter_le_B hI hr hij
  have h2 := inter_ge_size hI hr i j
  simp only [Inst.B, Inst.L, hn, ite_false, Inst.c] at h1 h2
  have : (2 : ℤ) + (I.H i ∩ I.H j).card ≤ I.h i + I.h j := by linarith
  exact_mod_cast this

theorem cRR_zero_tv (w : Fin 11) : cRR (graphOf I cfg) 0 (tv w) = ((cfg.M w).card : ℤ) := by
  unfold cRR
  rw [sum22, ar_self, zero_mul, zero_add]
  simp only [ar_zero_sv, ar_tv_sv, ar_zero_tv, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← sum_ind10]

theorem c66 (hI : WF I) (hr : Real I cfg) : ∑ i, I.c i ≤ 66 := by
  have hcol : ∀ w : Fin 11, ((cfg.M w).card : ℤ) ≤ 6 := fun w => by
    have hb := codeg_blue hr.1 (tv_ne_zero w).symm (not_adj_zero_tv w)
    rw [cRR_zero_tv] at hb
    have hd := (hr.2.1 (tv w)).2
    have hdR : degR (graphOf I cfg) (tv w) = ((graphOf I cfg).degree (tv w) : ℤ) :=
      LeapsInBounds.Proofs.BookRamseyGen.degree_card _ _
    have h10 : degR (graphOf I cfg) 0 = 10 := by
      unfold degR
      rw [sum22, ar_self, zero_add]
      simp only [ar_zero_sv, ar_zero_tv, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    have : degR (graphOf I cfg) (tv w) ≤ 10 := by rw [hdR]; exact_mod_cast hd
    linarith
  have hsum : ∑ w : Fin 11, (zJ cfg univ w : ℤ) = ∑ a ∈ univ, I.c a := by rw [← sum_col_J hI hr univ]; rfl
  have hz : ∀ w, (zJ cfg univ w : ℤ) = (cfg.M w).card := fun w => by simp [zJ, Cfg.M]
  simp only [hz] at hsum
  have : ∑ w : Fin 11, ((cfg.M w).card : ℤ) ≤ ∑ _w : Fin 11, (6 : ℤ) := Finset.sum_le_sum fun w _ => hcol w
  simp at this
  linarith

end LeapsInBounds.Proofs.BookRamsey4722.Ten
