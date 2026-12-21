module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Graph

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable {I : Inst} {cfg : Cfg}

theorem B_symm (hI : WF I) (i j : Fin 10) : I.B i j = I.B j i := by
  simp only [Inst.B, Inst.L, Finset.inter_comm (I.H i)]
  by_cases h : j ∈ I.H i
  · have h' : i ∈ I.H j := (hI.2.1 i j).1 h
    simp [h, h']
  · have h' : i ∉ I.H j := fun x => h ((hI.2.1 i j).2 x)
    simp only [h, h', ite_false]
    ring

theorem card_inter_eq_sum (A B : Finset (Fin 11)) :
    ((A ∩ B).card : ℤ) = ∑ w : Fin 11, if w ∈ A ∧ w ∈ B then (1 : ℤ) else 0 := by
  rw [Finset.sum_boole]; congr 2; ext w; simp

theorem sum_offDiag_inter (J : Finset (Fin 10)) :
    ∑ p ∈ J.offDiag, ((cfg.X p.1 ∩ cfg.X p.2).card : ℤ) =
      ∑ w : Fin 11, (((J.filter (w ∈ cfg.X ·)).card : ℤ) * ((J.filter (w ∈ cfg.X ·)).card - 1)) := by
  simp only [card_inter_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_boole]
  have e : J.offDiag.filter (fun p => w ∈ cfg.X p.1 ∧ w ∈ cfg.X p.2) = (J.filter (w ∈ cfg.X ·)).offDiag := by
    ext p; simp only [Finset.mem_filter, Finset.mem_offDiag]; tauto
  rw [e, Finset.offDiag_card]
  have : (J.filter (w ∈ cfg.X ·)).card ≤ (J.filter (w ∈ cfg.X ·)).card * (J.filter (w ∈ cfg.X ·)).card :=
    Nat.le_mul_self _
  push_cast [Nat.cast_sub this]
  ring

theorem sum_col_J (hI : WF I) (hr : Real I cfg) (J : Finset (Fin 10)) :
    ∑ w : Fin 11, ((J.filter (w ∈ cfg.X ·)).card : ℤ) = ∑ a ∈ J, I.c a := by
  have e : ∀ w : Fin 11, ((J.filter (w ∈ cfg.X ·)).card : ℤ) = ∑ a ∈ J, if w ∈ cfg.X a then (1 : ℤ) else 0 := by
    intro w; rw [Finset.sum_boole]
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← card_X hI hr a, Finset.sum_boole]
  congr 2; ext w; simp

theorem consec (z k : ℤ) : 2 * k * z - k * (k + 1) ≤ z * (z - 1) := by
  rcases le_or_gt z k with h | h
  · nlinarith
  · nlinarith

theorem inter_ge_J (hI : WF I) (hr : Real I cfg) (J : Finset (Fin 10)) {i j : Fin 10} (hi : i ∈ J) (hj : j ∈ J)
    (hij : i ≠ j) (k : ℤ) :
    2 * (I.B i j - (cfg.X i ∩ cfg.X j).card) ≤
      ∑ p ∈ J.offDiag, I.B p.1 p.2 - 2 * k * ∑ a ∈ J, I.c a + 11 * k * (k + 1) := by

  set D : Fin 10 × Fin 10 → ℤ := fun p => I.B p.1 p.2 - (cfg.X p.1 ∩ cfg.X p.2).card with hD
  have hD0 : ∀ p ∈ J.offDiag, 0 ≤ D p := by
    intro p hp
    have := inter_le_B hI hr (Finset.mem_offDiag.1 hp).2.2
    simp only [hD]; linarith
  have hpair : D (i, j) + D (j, i) ≤ ∑ p ∈ J.offDiag, D p := by
    have h1 : (i, j) ∈ J.offDiag := Finset.mem_offDiag.2 ⟨hi, hj, hij⟩
    have h2 : (j, i) ∈ J.offDiag := Finset.mem_offDiag.2 ⟨hj, hi, hij.symm⟩
    have hne : (i, j) ≠ (j, i) := fun h => hij (Prod.mk.inj h).1
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := D)
      (show ({(i, j), (j, i)} : Finset _) ⊆ J.offDiag by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> assumption)
      (fun p hp _ => hD0 p hp)
    rwa [Finset.sum_pair hne] at this
  have hsym : D (j, i) = D (i, j) := by
    simp only [hD, B_symm hI j i, Finset.inter_comm (cfg.X j)]
  have hsum : ∑ p ∈ J.offDiag, D p =
      ∑ p ∈ J.offDiag, I.B p.1 p.2 - ∑ w : Fin 11,
        (((J.filter (w ∈ cfg.X ·)).card : ℤ) * ((J.filter (w ∈ cfg.X ·)).card - 1)) := by
    simp only [hD, Finset.sum_sub_distrib, sum_offDiag_inter]
  have hconv : 2 * k * ∑ a ∈ J, I.c a - 11 * (k * (k + 1)) ≤ ∑ w : Fin 11,
      (((J.filter (w ∈ cfg.X ·)).card : ℤ) * ((J.filter (w ∈ cfg.X ·)).card - 1)) := by
    rw [← sum_col_J hI hr J, Finset.mul_sum]
    have := Finset.sum_le_sum (s := (univ : Finset (Fin 11)))
      (fun w _ => consec ((J.filter (w ∈ cfg.X ·)).card : ℤ) k)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this ⊢
    linarith
  have : 2 * D (i, j) ≤ ∑ p ∈ J.offDiag, D p := by linarith
  simp only [hD] at this
  linarith

end LeapsInBounds.Proofs.BookRamsey4722.Ten
