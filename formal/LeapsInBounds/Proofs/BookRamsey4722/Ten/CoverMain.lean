module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverRoot
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverIso
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Graph

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.Proofs.BookRamsey4722.TGlue Finset

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

def ShapeCoverSpec (L : List Inst) : Prop :=
  ∀ (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj], Valid G → (∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) →
    ∀ u, G.degree u = 10 → ∀ e₀ : Fin 10 → Fin 22, Function.Injective e₀ → (∀ i, G.Adj u (e₀ i)) →
      ∃ σ : Equiv.Perm (Fin 10), ∃ I ∈ L, (∀ i j : Fin 10, (I.adj i).testBit j.val ↔ G.Adj (e₀ (σ i)) (e₀ (σ j))) ∧
        ∀ i, I.e i + G.degree (e₀ (σ i)) = 10

def IsShape (I : Inst) (r : ℕ) : Prop := ∀ i : Fin 10, I.adj i = (shp r).getD i.val 0

def FactCodeOK (L : List Inst) : Prop :=
  ∀ I ∈ L, (I.fact = 1 → IsShape I 1 ∨ IsShape I 2) ∧ (I.fact = 2 → IsShape I 3 ∨ IsShape I 4) ∧
    (I.fact = 3 → IsShape I 5) ∧ (I.pet = true → IsShape I 5)

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

theorem cases22 : ∀ a : Fin 22, a = 0 ∨ (∃ i, a = sv i) ∨ ∃ w, a = tv w := by decide

def psiF (u : Fin 22) (e : Fin 10 → Fin 22) (t : Fin 11 → Fin 22) (a : Fin 22) : Fin 22 :=
  match part a with
  | .u => u
  | .s i => e i
  | .t w => t w

section Frame

variable {u : Fin 22} {e : Fin 10 → Fin 22} {t : Fin 11 → Fin 22}

theorem psiF_zero : psiF u e t 0 = u := by simp [psiF, part_zero]
theorem psiF_sv (i : Fin 10) : psiF u e t (sv i) = e i := by simp [psiF, part_sv]
theorem psiF_tv (w : Fin 11) : psiF u e t (tv w) = t w := by simp [psiF, part_tv]

structure Frame (G : SimpleGraph (Fin 22)) (u : Fin 22) (e : Fin 10 → Fin 22) (t : Fin 11 → Fin 22) : Prop where
  einj : Function.Injective e
  eadj : ∀ i, G.Adj u (e i)
  esurj : ∀ w, G.Adj u w → ∃ i, e i = w
  tinj : Function.Injective t
  tne : ∀ w, t w ≠ u
  tnadj : ∀ w, ¬ G.Adj u (t w)

theorem psiF_inj (F : Frame G u e t) : Function.Injective (psiF u e t) := by
  intro a b hab
  rcases cases22 a with rfl | ⟨i, rfl⟩ | ⟨w, rfl⟩ <;> rcases cases22 b with rfl | ⟨j, rfl⟩ | ⟨v, rfl⟩ <;>
    simp only [psiF_zero, psiF_sv, psiF_tv] at hab
  · rfl
  · exact absurd hab.symm (G.ne_of_adj (F.eadj j)).symm
  · exact absurd hab.symm (F.tne v)
  · exact absurd hab (G.ne_of_adj (F.eadj i)).symm
  · rw [F.einj hab]
  · exact absurd (hab ▸ F.eadj i) (F.tnadj v)
  · exact absurd hab (F.tne w)
  · exact absurd (hab ▸ F.eadj j) (F.tnadj w)
  · rw [F.tinj hab]

noncomputable def psi (F : Frame G u e t) : Fin 22 ≃ Fin 22 :=
  Equiv.ofBijective _ ((Finite.injective_iff_bijective).1 (psiF_inj F))

theorem psi_apply (F : Frame G u e t) (a : Fin 22) : psi F a = psiF u e t a := rfl

def cfgOf (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (e : Fin 10 → Fin 22) (t : Fin 11 → Fin 22) : Cfg where
  X i := univ.filter fun w => G.Adj (e i) (t w)
  Y w := univ.filter fun v => G.Adj (t w) (t v)

theorem iso_graphOf (F : Frame G u e t) {I : Inst} (hm : ∀ i j : Fin 10, (I.adj i).testBit j.val ↔ G.Adj (e i) (e j)) :
    IsoBy (graphOf I (cfgOf G e t)) G (psi F) := by
  have hH : ∀ i j, j ∈ I.H i ↔ G.Adj (e i) (e j) := fun i j => by
    simp only [Inst.H, setOf, mem_filter, mem_univ, true_and]; exact hm i j
  intro a b
  rw [psi_apply, psi_apply, adj_iff]
  rcases cases22 a with rfl | ⟨i, rfl⟩ | ⟨w, rfl⟩ <;> rcases cases22 b with rfl | ⟨j, rfl⟩ | ⟨v, rfl⟩ <;>
    simp only [psiF_zero, psiF_sv, psiF_tv, part_zero, part_sv, part_tv, rel, cfgOf, mem_filter, mem_univ,
      true_and, decide_eq_true_eq, ne_eq, sv_inj, tv_inj, not_true_eq_false, G.irrefl, hH,
      sv_ne_zero, tv_ne_zero, sv_ne_tv, not_false_eq_true, and_true, true_and, Bool.false_eq_true, and_false]
  · simp [F.eadj j, (sv_ne_zero j).symm]
  · simp [F.tnadj v]
  · simp [(F.eadj i).symm]
  · constructor
    · exact fun h => h.2.1
    · intro h; exact ⟨fun hij => G.ne_of_adj h (by rw [hij]), h, h.symm⟩
  · constructor
    · exact fun h => h.1
    · intro h; exact ⟨h, h⟩
  · exact ⟨False.elim, fun h => F.tnadj w h.symm⟩
  · constructor
    · exact fun h => h.2.1.symm
    · intro h; exact ⟨(sv_ne_tv j w).symm, h.symm, h.symm⟩
  · constructor
    · exact fun h => h.2.1
    · intro h; exact ⟨fun hwv => G.ne_of_adj h (by rw [hwv]), h, h.symm⟩

theorem locIso_of_shape (F : Frame G u e t) {I : Inst} (hm : ∀ i j : Fin 10, (I.adj i).testBit j.val ↔ G.Adj (e i) (e j))
    {r : ℕ} (hs : IsShape I r) : LocIso G u (shp r) :=
  ⟨e, F.einj, F.eadj, F.esurj, fun i j => by rw [hm i j |>.symm]; unfold madj; rw [← hs i]⟩

theorem p1_cfg (F : Frame G u e t) {I : Inst} (hm : ∀ i j : Fin 10, (I.adj i).testBit j.val ↔ G.Adj (e i) (e j))
    (hlab : ∀ i, I.e i + G.degree (e i) = 10) (h5 : ∀ v, degR G v = 10 → cls G v = 5) : FactP1 I (cfgOf G e t) := by
  intro i hi w hw
  have hX : G.Adj (e i) (t w) := by simpa [cfgOf] using hw
  have hd : degR G (e i) = 10 := by
    rw [LeapsInBounds.Proofs.BookRamseyGen.degree_card]; have := hlab i; rw [hi] at this; omega
  have key := p1_of (h5 _ hd) (F.eadj i).symm hX (fun h => F.tne w h.symm) (F.tnadj w)
  rw [← key]
  have : G.neighborFinset (e i) ∩ G.neighborFinset u ∩ G.neighborFinset (t w) =
      (I.H i ∩ (cfgOf G e t).M w).map ⟨e, F.einj⟩ := by
    ext x
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_map, Function.Embedding.coeFn_mk, Inst.H, setOf,
      Cfg.M, cfgOf, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨j, rfl⟩ := F.esurj x h2
      exact ⟨j, ⟨(hm i j).2 h1, h3.symm⟩, rfl⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨(hm i j).1 h1, F.eadj j⟩, h2.symm⟩
  rw [this, card_map]

end Frame

theorem cover_of (L : List Inst) (hsc : ShapeCoverSpec L) (hfc : FactCodeOK L) : CoverSpec L := by
  intro G _ hG hdeg ⟨u1, hu1⟩
  obtain ⟨u, hu, hmin, hlex⟩ := exists_root (G := G) ⟨u1, by rw [LeapsInBounds.Proofs.BookRamseyGen.degree_card, hu1]; rfl⟩
  have hu' : G.degree u = 10 := by rw [LeapsInBounds.Proofs.BookRamseyGen.degree_card] at hu; omega

  have hcS : (G.neighborFinset u).card = 10 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hu']
  set T := univ.filter fun w => w ≠ u ∧ ¬ G.Adj u w with hT
  have hcT : T.card = 11 := by
    have h1 : T = univ \ insert u (G.neighborFinset u) := by
      ext w; simp [T, SimpleGraph.mem_neighborFinset]
    have h2 : u ∉ G.neighborFinset u := by simp
    rw [h1, card_sdiff_of_subset (subset_univ _), card_insert_of_notMem h2, hcS]; rfl
  let e₀ := (G.neighborFinset u).orderEmbOfFin hcS
  let t := T.orderEmbOfFin hcT
  have he₀ : ∀ i, G.Adj u (e₀ i) := fun i => by
    have h := (G.neighborFinset u).orderEmbOfFin_mem hcS i
    rwa [SimpleGraph.mem_neighborFinset] at h
  obtain ⟨σ, I, hI, hm, hlab⟩ := hsc G hG hdeg u hu' e₀ (e₀.injective) he₀
  set e : Fin 10 → Fin 22 := fun i => e₀ (σ i) with he
  have hm' : ∀ i j : Fin 10, (I.adj i).testBit j.val ↔ G.Adj (e i) (e j) := hm
  have hlab' : ∀ i, I.e i + G.degree (e i) = 10 := hlab
  have F : Frame G u e t := by
    refine ⟨e₀.injective.comp σ.injective, fun i => he₀ (σ i), fun w hw => ?_, t.injective, fun w => ?_,
      fun w => ?_⟩
    · have hw' : w ∈ Set.range e₀ := by
        rw [Finset.range_orderEmbOfFin]; exact (SimpleGraph.mem_neighborFinset G u w).2 hw
      obtain ⟨k, hk⟩ := hw'
      exact ⟨σ.symm k, by simp [e, hk]⟩
    · have hmem : t w ∈ T := T.orderEmbOfFin_mem hcT w
      rw [hT, mem_filter] at hmem; exact hmem.2.1
    · have hmem : t w ∈ T := T.orderEmbOfFin_mem hcT w
      rw [hT, mem_filter] at hmem; exact hmem.2.2
  have iso := iso_graphOf F hm'
  have hshape : ∀ {r}, IsShape I r → 1 ≤ r → r ≤ 5 → r ≤ cls G u :=
    fun hs h1 h5 => le_cls u h1 h5 (locIso_of_shape F hm' hs)
  have hall : ∀ {r}, IsShape I r → 1 ≤ r → r ≤ 5 → ∀ v, degR G v = 10 → r ≤ cls G v :=
    fun hs h1 h5 v hv => (hshape hs h1 h5).trans (hmin v hv)
  refine ⟨I, hI, cfgOf G e t, ⟨valid_iso iso hG, fun v => by rw [degree_iso iso]; exact hdeg _, fun i => ?_⟩,
    ⟨fun h1 => ?_, fun h2 => ?_, fun h3 => ?_⟩, fun hp => ?_⟩
  · rw [degR_iso iso, psi_apply, psiF_sv, LeapsInBounds.Proofs.BookRamseyGen.degree_card]
    have := hlab' i; unfold Inst.d; push_cast [show I.e i ≤ 10 by omega]; omega
  · obtain ⟨hD, -, -, -⟩ := hfc I hI
    apply factD_iso iso; apply factD_of
    rcases hD h1 with hs | hs
    · exact fun v hv => le_trans (by norm_num) (hall hs (by norm_num) (by norm_num) v hv)
    · exact fun v hv => le_trans (by norm_num) (hall hs (by norm_num) (by norm_num) v hv)
  · obtain ⟨-, hTc, -, -⟩ := hfc I hI
    apply factT_iso iso; apply factT_of
    rcases hTc h2 with hs | hs
    · exact fun v hv => le_trans (by norm_num) (hall hs (by norm_num) (by norm_num) v hv)
    · exact fun v hv => le_trans (by norm_num) (hall hs (by norm_num) (by norm_num) v hv)
  · obtain ⟨-, -, hP, -⟩ := hfc I hI
    have h5 : ∀ v, degR G v = 10 → cls G v = 5 :=
      fun v hv => le_antisymm (cls_le v) (hall (hP h3) (by norm_num) le_rfl v hv)
    exact ⟨factT_iso iso (factT_of fun v hv => by rw [h5 v hv]; norm_num), p1_cfg F hm' hlab' h5⟩
  · obtain ⟨-, -, -, hP⟩ := hfc I hI
    have h5 : cls G u = 5 := le_antisymm (cls_le u) (hshape (hP hp) (by norm_num) le_rfl)
    exact isLexRoot_iso iso (by rw [psi_apply, psiF_zero]; exact hlex h5)

end LeapsInBounds.Proofs.BookRamsey4722.Ten
