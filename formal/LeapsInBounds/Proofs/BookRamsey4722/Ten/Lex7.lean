module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Lex7Core
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.FactEdge

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.Proofs.BookRamsey4722.TGlue Finset

set_option linter.concreteInstances false

namespace Lex7

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

theorem ar_nn (a b : Fin 22) : 0 ≤ ar G a b := by unfold ar; split_ifs <;> norm_num

theorem t3_nn (v a b c : Fin 22) : 0 ≤ ar G v a * ar G v b * ar G v c * ar G a b * ar G b c * ar G c a := by
  apply_rules [mul_nonneg, ar_nn]

theorem t4_nn (v a b c d : Fin 22) : 0 ≤ (if a = c ∨ b = d then (0 : ℤ) else 1) *
    (ar G v a * ar G v b * ar G v c * ar G v d * ar G a b * ar G b c * ar G c d * ar G d a) := by
  apply mul_nonneg
  · split_ifs <;> norm_num
  · apply_rules [mul_nonneg, ar_nn]

theorem card_N (v : Fin 22) : ((G.neighborFinset v).card : ℤ) = degR G v := by
  rw [SimpleGraph.card_neighborFinset_eq_degree, degree_card]

theorem lex_parts {u v : Fin 22} (h : lexKey G v ≤ lexKey G u) :
    omega G v ≤ omega G u ∧ (omega G v = omega G u → redDef G v = redDef G u → triN G v ≤ triN G u ∧
      (triN G v = triN G u → quadN G v ≤ quadN G u)) := by
  unfold lexKey at h
  rcases Prod.Lex.le_iff.1 h with h1 | ⟨h1, h2⟩
  · exact ⟨h1.le, fun e => absurd e (ne_of_lt h1)⟩
  refine ⟨h1.le, fun _ e2 => ?_⟩
  rcases Prod.Lex.le_iff.1 h2 with h3 | ⟨-, h4⟩
  · exact absurd e2 (ne_of_lt h3)
  rcases Prod.Lex.le_iff.1 h4 with h5 | ⟨h5, h6⟩
  · exact ⟨h5.le, fun e => absurd e (ne_of_lt h5)⟩
  refine ⟨h5.le, fun _ => ?_⟩
  rcases Prod.Lex.le_iff.1 h6 with h7 | ⟨h7, -⟩
  · exact h7.le
  · exact h7.le

theorem core_of_lex (hV : Valid G) (hw : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) (hT : FactT G)
    (hL : IsLexRoot G 0) (h0 : ∀ y, G.Adj 0 y → degR G y = 10) (hs : ∃ s, G.Adj 0 s)
    (htri0 : triN G 0 = 0) (hquad0 : quadN G 0 = 0) : Core G := by
  have hle10 : ∀ v, degR G v ≤ 10 := fun v => by rw [degree_card]; exact_mod_cast (hw v).2
  have hom0 : omega G 0 = 0 := by
    unfold omega; apply sum_eq_zero; intro y _
    unfold ar; split_ifs with h
    · rw [h0 y h]; ring
    · ring

  have nbr10 : ∀ v, degR G v = 10 → ∀ y, G.Adj v y → degR G y = 10 := by
    intro v hv y hy
    have hsum := (lex_parts (hL.2 v hv)).1
    rw [hom0] at hsum
    unfold omega at hsum
    have hnn : ∀ w ∈ (univ : Finset (Fin 22)), 0 ≤ ar G v w * (10 - degR G w) :=
      fun w _ => mul_nonneg (ar_nn v w) (by linarith [hle10 w])
    have h0' := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hsum (sum_nonneg hnn)) y (mem_univ y)
    simp only [ar, hy, ite_true, one_mul] at h0'
    linarith

  have all10 : ∀ v, degR G v = 10 := by
    obtain ⟨s, hs0⟩ := hs
    have hdeg0 : degR G 0 = 10 := hL.1
    have hdegs : degR G s = 10 := h0 s hs0
    have hsub : G.neighborFinset 0 ∪ G.neighborFinset s ⊆ univ.filter fun v => degR G v = 10 := by
      intro y hy
      rw [mem_filter]
      refine ⟨mem_univ y, ?_⟩
      rcases mem_union.1 hy with h | h
      · exact nbr10 0 hdeg0 y (mN.1 h)
      · exact nbr10 s hdegs y (mN.1 h)
    have h17 : 17 ≤ (G.neighborFinset 0 ∪ G.neighborFinset s).card := by
      have h1 := card_union_add_card_inter (G.neighborFinset 0) (G.neighborFinset s)
      have h2 := codeg_red hV (G.ne_of_adj hs0) hs0
      have h3 := codeg_eq_cRR G 0 s
      have c0 := card_N (G := G) 0
      have cs := card_N (G := G) s
      unfold codeg at h3
      zify at h1 ⊢
      linarith
    have hD := h17.trans (card_le_card hsub)
    intro z
    by_contra hz
    have hzD : G.neighborFinset z ⊆ (univ \ univ.filter fun v => degR G v = 10).erase z := by
      intro y hy
      rw [mem_erase, mem_sdiff]
      refine ⟨(G.ne_of_adj (mN.1 hy)).symm, mem_univ _, fun hyD => hz ?_⟩
      exact nbr10 y (mem_filter.1 hyD).2 z (mN.1 hy).symm
    have h1 := card_le_card hzD
    rw [card_erase_of_mem (mem_sdiff.2 ⟨mem_univ z, fun h => hz (mem_filter.1 h).2⟩),
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
    have h2 : 8 ≤ (G.neighborFinset z).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact (hw z).1
    omega
  have hdeg : ∀ v, (G.neighborFinset v).card = 10 := fun v => by
    have := card_N (G := G) v; rw [all10 v] at this; exact_mod_cast this
  have hred : ∀ a b, G.Adj a b → (G.neighborFinset a ∩ G.neighborFinset b).card = 3 := by
    intro a b h
    have := hT a b h (Or.inl (by have := hdeg a; rwa [SimpleGraph.card_neighborFinset_eq_degree] at this))
    exact this
  have hblue : ∀ a b, a ≠ b → ¬ G.Adj a b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 6 := by
    intro a b hne hn
    have h1 := codeg_blue hV hne hn
    have h2 := codeg_eq_cRR G a b
    unfold codeg at h2
    rw [all10, all10] at h1
    have : ((G.neighborFinset a ∩ G.neighborFinset b).card : ℤ) ≤ 6 := by linarith
    exact_mod_cast this

  have homv : ∀ v, omega G v = 0 := fun v => by
    unfold omega; apply sum_eq_zero; intro y _; rw [all10 y]; ring
  have hrd : ∀ v, redDef G v = 0 := fun v => by
    unfold redDef; apply sum_eq_zero; intro y _
    unfold ar; split_ifs with h
    · have h3 := codeg_eq_cRR G v y
      unfold codeg at h3
      rw [hred v y h] at h3
      rw [← h3]; ring
    · ring
  have hlv : ∀ v, triN G v ≤ 0 ∧ (triN G v = 0 → quadN G v ≤ 0) := by
    intro v
    have := (lex_parts (hL.2 v (all10 v))).2 (by rw [homv, homv]) (by rw [hrd, hrd])
    rw [htri0, hquad0] at this
    exact this
  have nn3 : ∀ v, ∀ a ∈ (univ : Finset (Fin 22)), 0 ≤ ∑ b, ∑ c,
      ar G v a * ar G v b * ar G v c * ar G a b * ar G b c * ar G c a :=
    fun v a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => t3_nn v a b c
  have htri : ∀ v, triN G v = 0 := fun v => le_antisymm (hlv v).1 (sum_nonneg (nn3 v))
  have nn4 : ∀ v, ∀ a ∈ (univ : Finset (Fin 22)), 0 ≤ ∑ b, ∑ c, ∑ d, (if a = c ∨ b = d then (0 : ℤ) else 1) *
      (ar G v a * ar G v b * ar G v c * ar G v d * ar G a b * ar G b c * ar G c d * ar G d a) :=
    fun v a _ => sum_nonneg fun b _ => sum_nonneg fun c _ => sum_nonneg fun d _ => t4_nn v a b c d
  have hquad : ∀ v, quadN G v = 0 := fun v =>
    le_antisymm ((hlv v).2 (htri v)) (sum_nonneg (nn4 v))
  refine ⟨hdeg, hred, hblue, ?_, ?_⟩
  · intro v a b c hva hvb hvc hab hbc hca
    have h := htri v
    unfold triN at h
    have e1 := (sum_eq_zero_iff_of_nonneg (nn3 v)).1 h a (mem_univ a)
    have e2 := (sum_eq_zero_iff_of_nonneg fun b _ => sum_nonneg fun c _ => t3_nn v a b c).1 e1 b (mem_univ b)
    have e3 := (sum_eq_zero_iff_of_nonneg fun c _ => t3_nn v a b c).1 e2 c (mem_univ c)
    simp [ar, hva, hvb, hvc, hab, hbc, hca] at e3
  · intro v a b c d hva hvb hvc hvd hab hbc hcd hda hac hbd
    have h := hquad v
    unfold quadN at h
    have hnn1 : ∀ b c d : Fin 22, 0 ≤ (if a = c ∨ b = d then (0 : ℤ) else 1) *
        (ar G v a * ar G v b * ar G v c * ar G v d * ar G a b * ar G b c * ar G c d * ar G d a) :=
      fun b c d => t4_nn v a b c d
    have e1 := (sum_eq_zero_iff_of_nonneg (nn4 v)).1 h a (mem_univ a)
    have e2 := (sum_eq_zero_iff_of_nonneg fun b _ => sum_nonneg fun c _ => sum_nonneg fun d _ =>
      hnn1 b c d).1 e1 b (mem_univ b)
    have e3 := (sum_eq_zero_iff_of_nonneg fun c _ => sum_nonneg fun d _ => hnn1 b c d).1 e2 c (mem_univ c)
    have e4 := (sum_eq_zero_iff_of_nonneg fun d _ => hnn1 b c d).1 e3 d (mem_univ d)
    simp [ar, hva, hvb, hvc, hvd, hab, hbc, hcd, hda, hac, hbd] at e4

end Lex7

theorem cases22 : ∀ w : Fin 22, w = 0 ∨ (∃ i, w = sv i) ∨ ∃ j, w = tv j := by decide

variable {I : Inst} {cfg : Cfg}

theorem zero_nbr {w : Fin 22} (h : (graphOf I cfg).Adj 0 w) : ∃ i, w = sv i := by
  rcases cases22 w with rfl | hi | ⟨j, rfl⟩
  · exact absurd h (graphOf I cfg).irrefl
  · exact hi
  · exact absurd h (not_adj_zero_tv j)

theorem tri0 (hI : WF I) (hp : I.pet = true) : triN (graphOf I cfg) 0 = 0 := by
  apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _; apply sum_eq_zero; intro c _
  unfold ar
  split_ifs with h1 h2 h3 h4 h5 h6 <;> simp
  obtain ⟨i, rfl⟩ := zero_nbr h1
  obtain ⟨j, rfl⟩ := zero_nbr h2
  obtain ⟨k, rfl⟩ := zero_nbr h3
  rw [adj_sv_sv hI] at h4 h5 h6
  have hk : k ∈ I.H i := (hI.2.1 i k).2 h6
  have e := (hI.2.2.2.2.2.2 hp).2.1 i j h4
  have hm : k ∈ I.H i ∩ I.H j := mem_inter.2 ⟨hk, h5⟩
  rw [e] at hm; exact absurd hm (notMem_empty k)

theorem quad0 (hI : WF I) (hp : I.pet = true) : quadN (graphOf I cfg) 0 = 0 := by
  apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _; apply sum_eq_zero; intro c _
  apply sum_eq_zero; intro d _
  by_cases h0 : a = c ∨ b = d
  · simp [h0]
  simp only [h0, ↓reduceIte, one_mul]
  unfold ar
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> simp
  obtain ⟨i, rfl⟩ := zero_nbr h1
  obtain ⟨j, rfl⟩ := zero_nbr h2
  obtain ⟨k, rfl⟩ := zero_nbr h3
  obtain ⟨l, rfl⟩ := zero_nbr h4
  rw [adj_sv_sv hI] at h5 h6 h7 h8
  simp only [sv_inj, not_or] at h0
  have hjk : j ∈ I.H k := (hI.2.1 k j).2 h6
  have hli : l ∈ I.H i := (hI.2.1 i l).2 h8
  by_cases hik : k ∈ I.H i
  · have e := (hI.2.2.2.2.2.2 hp).2.1 i k hik
    have hm : j ∈ I.H i ∩ I.H k := mem_inter.2 ⟨h5, hjk⟩
    rw [e] at hm; exact absurd hm (notMem_empty j)
  · have hc := (hI.2.2.2.2.2.2 hp).2.2 i k h0.1 hik
    have := card_le_one.1 hc j (mem_inter.2 ⟨h5, hjk⟩) l (mem_inter.2 ⟨hli, h7⟩)
    exact absurd this h0.2

theorem lex7Spec : Lex7Spec := by
  intro I hI hp he cfg hr hf hroot
  have hfact : I.fact = 3 := (hI.2.2.2.2.2.1).1 hp
  have hT : FactT (graphOf I cfg) := (hf.2.2 hfact).1
  have h0 : ∀ y, (graphOf I cfg).Adj 0 y → degR (graphOf I cfg) y = 10 := by
    intro y hy
    obtain ⟨i, rfl⟩ := zero_nbr hy
    rw [degree_card]; exact_mod_cast degree10 hr (he i)
  exact Lex7.core_false (Lex7.core_of_lex hr.1 hr.2.1 hT (hroot hp) h0 ⟨sv 0, adj_zero_sv 0⟩
    (tri0 hI hp) (quad0 hI hp))

end LeapsInBounds.Proofs.BookRamsey4722.Ten
