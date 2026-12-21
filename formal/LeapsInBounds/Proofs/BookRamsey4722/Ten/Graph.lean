module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Interface

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

theorem part_zero : part 0 = .u := by simp [part]

theorem part_sv (i : Fin 10) : part (sv i) = .s i := by
  have h1 : (sv i).val ≠ 0 := by simp [sv]
  have h2 : (sv i).val ≤ 10 := by simp [sv]
  simp only [part, h1, h2, dite_false, dite_true]
  congr 1

theorem part_tv (w : Fin 11) : part (tv w) = .t w := by
  have h1 : (tv w).val ≠ 0 := by simp [tv]
  have h2 : ¬ (tv w).val ≤ 10 := by simp [tv]
  simp only [part, h1, h2, dite_false]
  congr 1

theorem sv_inj {i j : Fin 10} : sv i = sv j ↔ i = j := by
  constructor
  · intro h; ext; have := congrArg Fin.val h; simp [sv] at this; exact this
  · rintro rfl; rfl

theorem tv_inj {w v : Fin 11} : tv w = tv v ↔ w = v := by
  constructor
  · intro h; ext; have := congrArg Fin.val h; simp [tv] at this; exact this
  · rintro rfl; rfl

theorem sv_ne_zero (i : Fin 10) : sv i ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [sv] at this

theorem tv_ne_zero (w : Fin 11) : tv w ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [tv] at this

theorem sv_ne_tv (i : Fin 10) (w : Fin 11) : sv i ≠ tv w := by
  intro h; have := congrArg Fin.val h; simp [sv, tv] at this; omega

def partEquiv : Fin 22 ≃ Option (Fin 10 ⊕ Fin 11) where
  toFun a := match part a with
    | .u => none
    | .s i => some (.inl i)
    | .t w => some (.inr w)
  invFun
    | none => 0
    | some (.inl i) => sv i
    | some (.inr w) => tv w
  left_inv := by decide
  right_inv := by decide

theorem sum22 {β : Type} [AddCommMonoid β] (F : Fin 22 → β) :
    ∑ a, F a = F 0 + ∑ i : Fin 10, F (sv i) + ∑ w : Fin 11, F (tv w) := by
  rw [← partEquiv.symm.sum_comp, Fintype.sum_option, Fintype.sum_sum_type, add_assoc]
  rfl

variable {I : Inst} {cfg : Cfg}

theorem adj_iff (a b : Fin 22) :
    (graphOf I cfg).Adj a b ↔ a ≠ b ∧ rel I cfg (part a) (part b) = true ∧ rel I cfg (part b) (part a) = true :=
  Iff.rfl

theorem adj_zero_sv (i : Fin 10) : (graphOf I cfg).Adj 0 (sv i) := by
  rw [adj_iff, part_zero, part_sv]; exact ⟨(sv_ne_zero i).symm, rfl, rfl⟩

theorem not_adj_zero_tv (w : Fin 11) : ¬ (graphOf I cfg).Adj 0 (tv w) := by
  rw [adj_iff, part_zero, part_tv]; simp [rel]

theorem adj_sv_sv (hI : WF I) (i j : Fin 10) : (graphOf I cfg).Adj (sv i) (sv j) ↔ j ∈ I.H i := by
  rw [adj_iff, part_sv, part_sv]
  simp only [rel, decide_eq_true_eq, ne_eq, sv_inj]
  constructor
  · exact fun h => h.2.1
  · intro h
    refine ⟨?_, h, (hI.2.1 i j).1 h⟩
    rintro rfl; exact hI.1 i h

theorem adj_sv_tv (i : Fin 10) (w : Fin 11) : (graphOf I cfg).Adj (sv i) (tv w) ↔ w ∈ cfg.X i := by
  rw [adj_iff, part_sv, part_tv]
  simp only [rel, decide_eq_true_eq, ne_eq, sv_ne_tv, not_false_eq_true, true_and, and_self]

theorem ar_zero_sv (i : Fin 10) : ar (graphOf I cfg) 0 (sv i) = 1 := by simp [ar, adj_zero_sv]
theorem ar_zero_tv (w : Fin 11) : ar (graphOf I cfg) 0 (tv w) = 0 := by simp [ar, not_adj_zero_tv]
theorem ar_sv_zero (i : Fin 10) : ar (graphOf I cfg) (sv i) 0 = 1 := by rw [ar_symm, ar_zero_sv]
theorem ar_sv_sv (hI : WF I) (i j : Fin 10) :
    ar (graphOf I cfg) (sv i) (sv j) = if j ∈ I.H i then 1 else 0 := by simp [ar, adj_sv_sv hI]
theorem ar_sv_tv (i : Fin 10) (w : Fin 11) :
    ar (graphOf I cfg) (sv i) (tv w) = if w ∈ cfg.X i then 1 else 0 := by simp [ar, adj_sv_tv]

theorem sum_ind10 (A : Finset (Fin 10)) : ∑ j : Fin 10, (if j ∈ A then (1 : ℤ) else 0) = A.card := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem sum_ind11 (A : Finset (Fin 11)) : ∑ w : Fin 11, (if w ∈ A then (1 : ℤ) else 0) = A.card := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem degR_sv (hI : WF I) (i : Fin 10) :
    degR (graphOf I cfg) (sv i) = 1 + (I.H i).card + (cfg.X i).card := by
  unfold degR
  rw [sum22, ar_sv_zero]
  simp only [ar_sv_sv hI, ar_sv_tv, sum_ind10, sum_ind11]

theorem ite_mul_ite {p q : Prop} [Decidable p] [Decidable q] :
    (if p then (1 : ℤ) else 0) * (if q then 1 else 0) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem cRR_sv_sv (hI : WF I) (i j : Fin 10) :
    cRR (graphOf I cfg) (sv i) (sv j) = 1 + (I.H i ∩ I.H j).card + (cfg.X i ∩ cfg.X j).card := by
  unfold cRR
  rw [sum22, ar_sv_zero, ar_sv_zero]
  simp only [ar_sv_sv hI, ar_sv_tv, ite_mul_ite, ← Finset.mem_inter, sum_ind10, sum_ind11]
  ring

theorem card_X (hI : WF I) (hr : Real I cfg) (i : Fin 10) : ((cfg.X i).card : ℤ) = I.c i := by
  have h := hr.2.2 i
  rw [degR_sv hI] at h
  simp only [Inst.c, Inst.h]
  linarith

theorem inter_le_B (hI : WF I) (hr : Real I cfg) {i j : Fin 10} (hij : i ≠ j) :
    ((cfg.X i ∩ cfg.X j).card : ℤ) ≤ I.B i j := by
  have ne : sv i ≠ sv j := fun h => hij (sv_inj.1 h)
  have hc := cRR_sv_sv (cfg := cfg) hI i j
  simp only [Inst.B, Inst.L]
  split_ifs with hj
  · have := codeg_red hr.1 ne ((adj_sv_sv hI i j).2 hj)
    linarith
  · have := codeg_blue hr.1 ne (fun h => hj ((adj_sv_sv hI i j).1 h))
    rw [hr.2.2 i, hr.2.2 j] at this
    simp only [Inst.d] at this ⊢
    linarith

theorem inter_ge_size (hI : WF I) (hr : Real I cfg) (i j : Fin 10) :
    I.c i + I.c j - 11 ≤ ((cfg.X i ∩ cfg.X j).card : ℤ) := by
  have h1 := card_X hI hr i
  have h2 := card_X hI hr j
  have hu := Finset.card_union_add_card_inter (cfg.X i) (cfg.X j)
  have hle : (cfg.X i ∪ cfg.X j).card ≤ 11 := by
    simpa using Finset.card_le_univ (cfg.X i ∪ cfg.X j)
  omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten
