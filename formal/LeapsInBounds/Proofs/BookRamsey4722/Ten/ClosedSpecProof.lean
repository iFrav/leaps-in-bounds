module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.ClosedSym

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable {I : Inst} {tab : Tab} {auts : List (Fin 10 → Fin 10)}

def inSeq (cfg : Cfg) : List ℕ := pairs.map fun p => (cfg.X p.1 ∩ cfg.X p.2).card

theorem card_act_inter (σ π) (cfg : Cfg) (i j : Fin 10) :
    ((act σ π cfg).X i ∩ (act σ π cfg).X j).card = (cfg.X (σ i) ∩ cfg.X (σ j)).card := by
  simp only [act]
  rw [← Finset.map_inter, Finset.card_map]

theorem inSeq_act (σ π) (cfg : Cfg) :
    inSeq (act σ π cfg) = pairs.map fun p => (cfg.X (σ p.1) ∩ cfg.X (σ p.2)).card := by
  simp only [inSeq, card_act_inter]

theorem lexBelow_lt (l : List (Fin 10 × Fin 10)) (oa ob : Fin 10 × Fin 10 → Option ℕ) (A B : Fin 10 × Fin 10 → ℕ)
    (ha : ∀ p, oa p = none ∨ oa p = some (A p)) (hb : ∀ p, ob p = none ∨ ob p = some (B p))
    (h : lexBelow (l.map fun p => (oa p, ob p)) = true) : l.map A < l.map B := by
  induction l with
  | nil => simp [lexBelow] at h
  | cons p l ih =>
    rw [List.map_cons] at h
    rcases ha p with h1 | h1 <;> rcases hb p with h2 | h2
    · rw [h1, h2] at h; simp [lexBelow] at h
    · rw [h1, h2] at h; simp [lexBelow] at h
    · rw [h1, h2] at h; simp [lexBelow] at h
    · rw [h1, h2] at h
      simp only [lexBelow] at h
      rw [List.map_cons, List.map_cons]
      by_cases hlt : A p < B p
      · exact List.cons_lt_cons_of_lt hlt
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)] at h
        by_cases heq : A p = B p
        · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)] at h
          rw [heq]; exact List.cons_lt_cons_self.mpr (ih h)
        · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)] at h; simp at h

theorem lex_lt {s : State} {cfg : Cfg} (hext : Extends s cfg) (σ : Equiv.Perm (Fin 10)) (h : LexBelow s σ) :
    inSeq cfg < inSeq (act σ 1 cfg) := by
  rw [inSeq_act, inSeq]
  refine lexBelow_lt pairs (inter s) (fun p => inter s (σ p.1, σ p.2)) _ _ (fun p => ?_) (fun p => ?_) h
  · unfold inter
    split_ifs with hp
    · right; rw [hext _ hp.1, hext _ hp.2]
    · left; rfl
  · unfold inter
    split_ifs with hp
    · right; simp only; rw [hext _ hp.1, hext _ hp.2]
    · left; rfl

def LexMax (auts : List (Fin 10 → Fin 10)) (cfg : Cfg) : Prop :=
  ∀ σ : Equiv.Perm (Fin 10), ⇑σ ∈ auts → ¬ inSeq cfg < inSeq (act σ 1 cfg)

theorem isAut_of_autsOK (hA : AutsOK I auts) {σ : Equiv.Perm (Fin 10)} (hσ : ⇑σ ∈ auts) : IsAut I σ :=
  fun i j => ⟨(hA σ hσ).2.1 i j, (hA σ hσ).2.2 i⟩

theorem isAut_trans {σ ρ : Equiv.Perm (Fin 10)} (h1 : IsAut I σ) (h2 : IsAut I ρ) : IsAut I (σ.trans ρ) := by
  intro i j
  simp only [Equiv.trans_apply]
  exact ⟨((h2 (σ i) (σ j)).1).trans (h1 i j).1, ((h2 (σ i) (σ j)).2).trans (h1 i j).2⟩

theorem exists_lexMax (hI : WF I) (hA : AutsOK I auts) {cfg : Cfg} (hr : Real I cfg) (hf : FactOK I cfg) :
    ∃ cfg', Real I cfg' ∧ FactOK I cfg' ∧ LexMax auts cfg' := by
  classical
  obtain ⟨ρ, hρ, hmax⟩ := Finset.exists_max_image ((univ : Finset (Equiv.Perm (Fin 10))).filter (IsAut I))
    (fun ρ => inSeq (act ρ 1 cfg)) ⟨1, by simp [IsAut]⟩
  have hρ' : IsAut I ρ := (Finset.mem_filter.1 hρ).2
  refine ⟨act ρ 1 cfg, act_real hI hρ' hr, act_fact hI hρ' hf, fun σ hσ hlt => ?_⟩
  have hs := isAut_trans (isAut_of_autsOK hA hσ) hρ'
  have hle := hmax (σ.trans ρ) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩)
  have e : inSeq (act σ 1 (act ρ 1 cfg)) = inSeq (act (σ.trans ρ) 1 cfg) := by
    rw [inSeq_act, inSeq_act]
    simp only [card_act_inter, Equiv.trans_apply]
  rw [e] at hlt
  exact absurd hle (not_le.2 hlt)

theorem lexMax_col {cfg : Cfg} {π : Equiv.Perm (Fin 11)} (h : LexMax auts cfg) : LexMax auts (act 1 π cfg) := by
  intro σ hσ hlt
  apply h σ hσ
  have e1 : inSeq (act 1 π cfg) = inSeq cfg := by rw [inSeq_act]; rfl
  have e2 : inSeq (act σ 1 (act 1 π cfg)) = inSeq (act σ 1 cfg) := by
    rw [inSeq_act, inSeq_act]; simp only [card_act_inter]; rfl
  rwa [e1, e2] at hlt

theorem exists_tie {s : State} {cfg : Cfg} (hext : Extends s cfg) (r : Fin 10) :
    ∃ π : Equiv.Perm (Fin 11), (∀ i ∈ s.P, (act 1 π cfg).X i = cfg.X i) ∧ TieOK s ((act 1 π cfg).X r) := by
  classical
  set Gp := (univ : Finset (Equiv.Perm (Fin 11))).filter (fun π => ∀ i ∈ s.P, ∀ w, π w ∈ cfg.X i ↔ w ∈ cfg.X i)
  let pot : Equiv.Perm (Fin 11) → ℕ := fun π => ∑ v ∈ (act 1 π cfg).X r, (11 - v.val)
  obtain ⟨π, hπ, hmax⟩ := Finset.exists_max_image Gp pot ⟨1, by simp [Gp]⟩
  have hπ' := (Finset.mem_filter.1 hπ).2
  have hfix : ∀ i ∈ s.P, (act 1 π cfg).X i = cfg.X i := by
    intro i hi; ext w; rw [mem_act_X]; exact hπ' i hi w
  refine ⟨π, hfix, fun w hw htie hw1 => ?_⟩
  by_contra hw0
  set w1 : Fin 11 := ⟨w.val + 1, hw⟩
  have hne : w ≠ w1 := by intro h; have := congrArg Fin.val h; simp [w1] at this
  set τ := Equiv.swap w w1

  have hτ : τ.trans π ∈ Gp := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi v => ?_⟩
    simp only [Equiv.trans_apply]
    rw [hπ' i hi]
    have ht := htie i hi
    rw [← hext i hi] at ht
    by_cases h1 : v = w
    · subst h1; simp only [τ, Equiv.swap_apply_left]; exact ht.symm
    · by_cases h2 : v = w1
      · subst h2; simp only [τ, Equiv.swap_apply_right]; exact ht
      · simp only [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hle := hmax _ hτ
  have hX : (act 1 (τ.trans π) cfg).X r = ((act 1 π cfg).X r).map τ.toEmbedding := by
    ext v
    simp only [mem_act_X, Equiv.trans_apply, Finset.mem_map_equiv]
    simp [τ, Equiv.symm_swap]
  have hpot : pot (τ.trans π) = pot π + 1 := by
    simp only [pot]
    rw [hX, Finset.sum_map]
    have hsum : ∑ v ∈ (act 1 π cfg).X r, (11 - (τ v).val) =
        ∑ v ∈ (act 1 π cfg).X r, (11 - v.val) + 1 := by
      have hpt : ∀ v ∈ (act 1 π cfg).X r, v ≠ w1 → (11 - (τ v).val) = (11 - v.val) := by
        intro v hv hv1
        have hvw : v ≠ w := fun h => hw0 (h ▸ hv)
        simp only [τ, Equiv.swap_apply_of_ne_of_ne hvw hv1]
      rw [← Finset.add_sum_erase _ _ hw1, ← Finset.add_sum_erase _ _ hw1,
        Finset.sum_congr rfl (fun v hv => hpt v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv))]
      simp only [τ, Equiv.swap_apply_right, w1]
      have := w.isLt
      omega
    simpa using hsum
  omega

theorem closed_false (hI : WF I) (hA : AutsOK I auts) (htab : TabSound I tab) :
    ∀ s, Closed I tab auts s → ∀ cfg, Real I cfg → FactOK I cfg → LexMax auts cfg → Extends s cfg → False := by
  intro s hc
  induction hc with
  | branch s r hr h ih =>
    intro cfg hreal hf hlm hext
    obtain ⟨π, hfix, htie⟩ := exists_tie hext r
    have hid : IsAut I (1 : Equiv.Perm (Fin 10)) := fun i j => by simp
    refine ih _ ?_ htie (act 1 π cfg) (act_real hI hid hreal) (act_fact hI hid hf) (lexMax_col hlm) ?_
    · rw [act, Finset.card_map]; exact card_X hI hreal r
    · intro i hi
      simp only [State.place, Finset.mem_insert] at hi
      by_cases hir : i = r
      · subst hir; simp [State.place]
      · rcases hi with h | h
        · exact absurd h hir
        · simp only [State.place, Function.update_of_ne hir]; rw [hfix i h]; exact hext i h
  | dead s h => intro cfg hreal hf _ hext; exact nodeDead_false hI htab hreal hf hext h
  | lex s σ hσ h =>
    intro cfg hreal hf hlm hext
    have hb := (hA σ hσ).1
    set σ' := Equiv.ofBijective σ hb
    have e : ⇑σ' = σ := rfl
    exact hlm σ' (e ▸ hσ) (lex_lt hext σ' (e ▸ h))
  | stars s hfull h => intro cfg hreal hf _ hext; exact stars_false hI htab hreal hf hfull hext h

theorem closedSpec : ClosedSpec := by
  intro I tab auts hI htab hA hc cfg hr hf
  obtain ⟨cfg', hr', hf', hlm⟩ := exists_lexMax hI hA hr hf
  exact closed_false hI hA htab s0 hc cfg' hr' hf' hlm (fun i hi => by simp [s0] at hi)

end LeapsInBounds.Proofs.BookRamsey4722.Ten
