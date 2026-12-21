module

public import LeapsInBounds.Proofs.BookRamseyGen.Basic
public import LeapsInBounds.Proofs.DegreeWindowDiv

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722

open LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.Proofs.DegreeWindowDiv LeapsInBounds.BookRamsey Finset

instance cell : Cell := ⟨4, 7, 22, by decide, by decide, by decide, by decide⟩

set_option linter.concreteInstances false

theorem m_eq : Cell.m = 4 := rfl
theorem n_eq : Cell.n = 7 := rfl
theorem N_eq : Cell.N = 22 := rfl
theorem CR_eq : (CR : ℤ) = 3 := rfl
theorem CB_eq : (CB : ℤ) = 6 := rfl
theorem card_eq : (Fintype.card (Fin Cell.N) : ℤ) = 22 := by rw [Fintype.card_fin, N_eq]; rfl

variable (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]

def Valid : Prop := ¬ HasBook G 4 ∧ ¬ HasBook Gᶜ 7

variable {G}

theorem degree_window (hG : Valid G) (v : Fin 22) : 5 ≤ G.degree v ∧ G.degree v ≤ 13 := by
  have up := deg_lt (by norm_num) (by norm_num) hG.1 hG.2 v (by decide)
  have lo := compl_deg_lt (by norm_num) (by norm_num) hG.1 hG.2 v (by decide)
  rw [G.degree_compl, Fintype.card_fin] at lo
  have := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at this
  omega

theorem tdef_nonneg' (hG : Valid G) (u v : Fin 22) : 0 ≤ tdef G u v :=
  tdef_nonneg (V := Fin Cell.N) G hG.1 hG.2 u v

theorem codeg_red (hG : Valid G) {u v : Fin 22} (ne : u ≠ v) (adj : G.Adj u v) : cRR G u v ≤ 3 := by
  have h := (counts_red (V := Fin Cell.N) G ne adj).1
  have := tdef_nonneg' hG u v
  linarith [CR_eq]

theorem codeg_blue (hG : Valid G) {u v : Fin 22} (ne : u ≠ v) (nadj : ¬ G.Adj u v) :
    cRR G u v ≤ degR G u + degR G v - 14 := by
  have h := counts_blue (V := Fin Cell.N) G ne nadj
  have := tdef_nonneg' hG u v
  linarith [h.1, h.2.1, CB_eq, card_eq]

theorem sum_ab_row (u : Fin 22) (F : Fin 22 → ℤ) :
    ∑ v, ab G u v * F v = ∑ v, F v - F u - ∑ v, ar G u v * F v := by
  have e : ∀ v, ab G u v * F v = (F v - (if v = u then F v else 0)) - ar G u v * F v := by
    intro v; simp only [ab]; split_ifs <;> ring
  rw [sum_congr rfl (fun v _ => e v), sum_sub_distrib, sum_sub_distrib, sum_ite_eq']
  simp

theorem rowSum_eq (u : Fin 22) :
    rhoAct G u = 38 * degR G u - degR G u ^ 2 - 294 + ∑ v, degR G v - 2 * ∑ w, ar G u w * degR G w := by
  rw [rhoAct_formula, CR_eq, CB_eq, Fintype.card_fin]
  push_cast
  have e1 := sum_ab_row (G := G) u (fun v => degR G u + degR G v + 6 + 2 - 22)
  have e2 : ∑ w, ar G u w * (degR G w - 1) = ∑ w, ar G u w * degR G w - degR G u := by
    simp only [mul_sub, mul_one, sum_sub_distrib, degR]
  have e3 : ∑ v : Fin 22, (degR G u + degR G v + 6 + 2 - 22) = 22 * degR G u + ∑ v, degR G v - 14 * 22 := by
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have e4 : ∑ v, ar G u v * (degR G u + degR G v + 6 + 2 - 22) =
      degR G u * degR G u + ∑ v, ar G u v * degR G v - 14 * degR G u := by
    have : ∀ v, ar G u v * (degR G u + degR G v + 6 + 2 - 22) =
        degR G u * ar G u v + ar G u v * degR G v - 14 * ar G u v := by intro v; ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    simp only [degR]
  rw [e1, e3, e4, e2]
  ring

theorem fZ_eq (d : ℤ) : fZ d = 6 - 3 * (d - 10) ^ 2 := by
  simp only [fZ, CR, CB, NV, m_eq, n_eq, N_eq]; push_cast; ring

theorem total_deficiency : ∑ u, rhoAct G u = 132 - 3 * ∑ u, ((G.degree u : ℤ) - 10) ^ 2 := by
  have := rhoAct_totalN (G := G)
  simp only [fZ_eq] at this
  refine this.trans ?_
  rw [sum_sub_distrib, ← mul_sum]
  simp [N_eq]

theorem degree_budget (hG : Valid G) : ∑ u, ((G.degree u : ℤ) - 10) ^ 2 ≤ 44 := by
  have h := total_deficiency (G := G)
  have : 0 ≤ ∑ u, rhoAct G u := sum_nonneg fun u _ => rhoAct_nonneg (G := G) hG.1 hG.2 u
  linarith

end LeapsInBounds.Proofs.BookRamsey4722
