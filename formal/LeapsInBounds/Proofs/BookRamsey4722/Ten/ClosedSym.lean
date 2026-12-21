module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.ClosedSound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.BookRamsey Finset

set_option linter.concreteInstances false

def PermIso (G G' : SimpleGraph (Fin 22)) (φ : Equiv.Perm (Fin 22)) : Prop :=
  ∀ a b, G'.Adj a b ↔ G.Adj (φ a) (φ b)

section PermIso
variable {G G' : SimpleGraph (Fin 22)} [DecidableRel G.Adj] [DecidableRel G'.Adj] {φ : Equiv.Perm (Fin 22)}

omit [DecidableRel G.Adj] [DecidableRel G'.Adj] in
theorem hasBook_of_permIso (h : PermIso G G' φ) {m : ℕ} (hb : HasBook G' m) : HasBook G m := by
  obtain ⟨u, v, huv, s, hs, hw⟩ := hb
  refine ⟨φ u, φ v, (h u v).1 huv, s.map φ.toEmbedding, by simp [hs], fun w hw' => ?_⟩
  obtain ⟨w0, hw0, rfl⟩ := Finset.mem_map.1 hw'
  exact ⟨(h u w0).1 (hw w0 hw0).1, (h v w0).1 (hw w0 hw0).2⟩

omit [DecidableRel G.Adj] [DecidableRel G'.Adj] in
theorem permIso_compl (h : PermIso G G' φ) : PermIso Gᶜ G'ᶜ φ := by
  intro a b
  simp only [SimpleGraph.compl_adj, h a b, ne_eq, EmbeddingLike.apply_eq_iff_eq]

omit [DecidableRel G.Adj] [DecidableRel G'.Adj] in
theorem valid_of_permIso (h : PermIso G G' φ) (hv : Valid G) : Valid G' :=
  ⟨fun hb => hv.1 (hasBook_of_permIso h hb), fun hb => hv.2 (hasBook_of_permIso (permIso_compl h) hb)⟩

theorem ar_permIso (h : PermIso G G' φ) (a b : Fin 22) : ar G' a b = ar G (φ a) (φ b) := by
  simp only [ar, h a b]

theorem degR_permIso (h : PermIso G G' φ) (a : Fin 22) : degR G' a = degR G (φ a) := by
  unfold degR
  simp only [ar_permIso h]
  exact Equiv.sum_comp φ (fun w => ar G (φ a) w)

theorem degree_permIso (h : PermIso G G' φ) (a : Fin 22) : G'.degree a = G.degree (φ a) := by
  have := degR_permIso h a
  rw [degree_card, degree_card] at this
  exact_mod_cast this

theorem codeg_permIso (h : PermIso G G' φ) (a b : Fin 22) : codeg G' a b = codeg G (φ a) (φ b) := by
  have : cRR G' a b = cRR G (φ a) (φ b) := by
    unfold cRR
    simp only [ar_permIso h]
    exact Equiv.sum_comp φ (fun w => ar G (φ a) w * ar G (φ b) w)
  rw [← codeg_eq_cRR, ← codeg_eq_cRR] at this
  exact_mod_cast this

theorem factT_permIso (h : PermIso G G' φ) (hT : FactT G) : FactT G' := by
  intro a b hab h10
  rw [codeg_permIso h]
  exact hT _ _ ((h a b).1 hab) (by rw [degree_permIso h, degree_permIso h] at h10; exact h10)

theorem factD_permIso (h : PermIso G G' φ) (hD : FactD G) : FactD G' := by
  intro a b hab h10
  rw [codeg_permIso h]
  exact hD _ _ ((h a b).1 hab) (by rw [degree_permIso h, degree_permIso h] at h10; exact h10)

end PermIso

def IsAut (I : Inst) (σ : Equiv.Perm (Fin 10)) : Prop := ∀ i j, (σ j ∈ I.H (σ i) ↔ j ∈ I.H i) ∧ I.e (σ i) = I.e i

def act (σ : Equiv.Perm (Fin 10)) (π : Equiv.Perm (Fin 11)) (cfg : Cfg) : Cfg :=
  ⟨fun i => (cfg.X (σ i)).map π.symm.toEmbedding, fun v => (cfg.Y (π v)).map π.symm.toEmbedding⟩

def phi (σ : Equiv.Perm (Fin 10)) (π : Equiv.Perm (Fin 11)) : Equiv.Perm (Fin 22) :=
  partEquiv.trans ((Equiv.optionCongr (Equiv.sumCongr σ π)).trans partEquiv.symm)

theorem phi_zero (σ π) : phi σ π 0 = 0 := by
  simp [phi, partEquiv, part_zero]
theorem phi_sv (σ π) (i : Fin 10) : phi σ π (sv i) = sv (σ i) := by
  simp [phi, partEquiv, part_sv]
theorem phi_tv (σ π) (w : Fin 11) : phi σ π (tv w) = tv (π w) := by
  simp [phi, partEquiv, part_tv]

theorem cases22 (a : Fin 22) : a = 0 ∨ (∃ i, a = sv i) ∨ ∃ w, a = tv w := by
  revert a; decide

theorem mem_act_X {σ π} {cfg : Cfg} {i : Fin 10} {w : Fin 11} : w ∈ (act σ π cfg).X i ↔ π w ∈ cfg.X (σ i) := by
  simp [act, Finset.mem_map_equiv]

theorem mem_act_Yr {σ π} {cfg : Cfg} {v v' : Fin 11} : v' ∈ (act σ π cfg).Yr v ↔ π v' ∈ cfg.Yr (π v) := by
  simp [Cfg.Yr, act, Finset.mem_map_equiv, EmbeddingLike.apply_eq_iff_eq]

variable {I : Inst} {cfg : Cfg}

theorem act_permIso (hI : WF I) {σ π} (hσ : IsAut I σ) :
    PermIso (graphOf I cfg) (graphOf I (act σ π cfg)) (phi σ π) := by
  intro a b
  rcases cases22 a with rfl | ⟨i, rfl⟩ | ⟨w, rfl⟩ <;> rcases cases22 b with rfl | ⟨j, rfl⟩ | ⟨v, rfl⟩ <;>
    simp only [phi_zero, phi_sv, phi_tv]
  · simp
  · simp [adj_zero_sv]
  · simp [not_adj_zero_tv]
  · exact ⟨fun _ => (adj_zero_sv _).symm, fun _ => (adj_zero_sv _).symm⟩
  · rw [adj_sv_sv hI, adj_sv_sv hI, (hσ i j).1]
  · rw [adj_sv_tv, adj_sv_tv, mem_act_X]
  · exact ⟨fun h => absurd h.symm (not_adj_zero_tv _), fun h => absurd h.symm (not_adj_zero_tv _)⟩
  · rw [adj_tv_sv, adj_tv_sv, mem_act_X]
  · rw [adj_tv_tv, adj_tv_tv, mem_act_Yr]

theorem act_real (hI : WF I) {σ π} (hσ : IsAut I σ) (hr : Real I cfg) : Real I (act σ π cfg) := by
  have h := act_permIso (cfg := cfg) (π := π) hI hσ
  refine ⟨valid_of_permIso h hr.1, fun v => ?_, fun i => ?_⟩
  · rw [degree_permIso h]; exact hr.2.1 _
  · rw [degR_permIso h, phi_sv, hr.2.2 (σ i)]
    simp [Inst.d, (hσ i i).2]

theorem act_M {σ π} (w : Fin 11) : (act σ π cfg).M w = (cfg.M (π w)).map σ.symm.toEmbedding := by
  ext j; simp [Cfg.M, mem_act_X, Finset.mem_map_equiv]

theorem act_fact (hI : WF I) {σ π} (hσ : IsAut I σ) (hf : FactOK I cfg) :
    FactOK I (act σ π cfg) := by
  have h := act_permIso (cfg := cfg) (π := π) hI hσ
  refine ⟨fun h1 => factD_permIso h (hf.1 h1), fun h2 => factT_permIso h (hf.2.1 h2),
    fun h3 => ⟨factT_permIso h (hf.2.2 h3).1, fun i he w hw => ?_⟩⟩
  have hp1 := (hf.2.2 h3).2 (σ i) (by rw [(hσ i i).2]; exact he) (π w) (mem_act_X.1 hw)
  rw [← hp1, act_M]
  have : I.H i ∩ (cfg.M (π w)).map σ.symm.toEmbedding = (I.H (σ i) ∩ cfg.M (π w)).map σ.symm.toEmbedding := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_map_equiv, Equiv.symm_symm]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hσ i j).1.2 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hσ i j).1.1 h1, h2⟩
  rw [this, Finset.card_map]

end LeapsInBounds.Proofs.BookRamsey4722.Ten
