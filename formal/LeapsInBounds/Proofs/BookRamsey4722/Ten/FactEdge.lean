module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.PairBound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

theorem codeg_eq_cRR (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (a b : Fin 22) :
    (codeg G a b : ℤ) = cRR G a b := by
  have e : G.neighborFinset a ∩ G.neighborFinset b = univ.filter (fun w => G.Adj a w ∧ G.Adj b w) := by
    ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [codeg, e, Finset.card_filter]
  simp only [cRR, ar, Nat.cast_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases h1 : G.Adj a w <;> by_cases h2 : G.Adj b w <;> simp [h1, h2]

variable {I : Inst} {cfg : Cfg}

theorem degree_sv (hr : Real I cfg) (i : Fin 10) : ((graphOf I cfg).degree (sv i) : ℤ) = I.d i := by
  rw [← degree_card]; exact hr.2.2 i

theorem degree10 (hr : Real I cfg) {i : Fin 10} (h : I.e i = 0) : (graphOf I cfg).degree (sv i) = 10 := by
  have := degree_sv hr i
  simp only [Inst.d, h] at this
  exact_mod_cast this

theorem codeg_edge (hI : WF I) (i j : Fin 10) :
    (codeg (graphOf I cfg) (sv i) (sv j) : ℤ) = 1 + (I.H i ∩ I.H j).card + (cfg.X i ∩ cfg.X j).card := by
  rw [codeg_eq_cRR, cRR_sv_sv hI]

theorem B_edge {i j : Fin 10} (hj : j ∈ I.H i) : I.B i j = 2 - (I.H i ∩ I.H j).card := by
  simp only [Inst.B, Inst.L, hj, ite_true]; ring

theorem fact_T_edge (hI : WF I) (hr : Real I cfg) (hT : FactT (graphOf I cfg)) {i j : Fin 10} (hj : j ∈ I.H i)
    (h10 : I.e i = 0 ∨ I.e j = 0) : ((cfg.X i ∩ cfg.X j).card : ℤ) = I.B i j := by
  have hadj := (adj_sv_sv (cfg := cfg) hI i j).2 hj
  have h := hT _ _ hadj (h10.imp (degree10 hr) (degree10 hr))
  have hc := codeg_edge (cfg := cfg) hI i j
  have h3 : (codeg (graphOf I cfg) (sv i) (sv j) : ℤ) = 3 := by exact_mod_cast h
  rw [B_edge hj]
  linarith

theorem fact_D_edge (hI : WF I) (hr : Real I cfg) (hD : FactD (graphOf I cfg)) {i j : Fin 10} (hj : j ∈ I.H i)
    (h10 : I.e i = 0 ∨ I.e j = 0) : I.B i j - 1 ≤ ((cfg.X i ∩ cfg.X j).card : ℤ) := by
  have hadj := (adj_sv_sv (cfg := cfg) hI i j).2 hj
  have h := hD _ _ hadj (h10.imp (degree10 hr) (degree10 hr))
  have hc := codeg_edge (cfg := cfg) hI i j
  have h' : (2 : ℤ) ≤ codeg (graphOf I cfg) (sv i) (sv j) := by exact_mod_cast h
  rw [B_edge hj]
  linarith

theorem B_pet (hI : WF I) (hp : I.pet = true) {i j : Fin 10} (hj : j ∈ I.H i) : I.B i j = 2 := by
  rw [B_edge hj, ((hI.2.2.2.2.2.2 hp).2.1 i j hj)]
  simp

end LeapsInBounds.Proofs.BookRamsey4722.Ten
