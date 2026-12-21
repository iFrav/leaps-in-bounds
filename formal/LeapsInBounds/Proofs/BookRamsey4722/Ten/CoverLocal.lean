module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverMain
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Gen10Sound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.Proofs.BookRamsey4722.TGlue Finset

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

def inst0 (A e : Fin 10 → ℕ) : Inst := ⟨A, e, 0, false⟩

def KernCoverSpec (L : List Inst) : Prop :=
  ∀ A e : Fin 10 → ℕ, WF (inst0 A e) → (∃ cfg, Real (inst0 A e) cfg) →
    ∃ σ : Equiv.Perm (Fin 10), ∃ I ∈ L, (∀ i j : Fin 10, (I.adj i).testBit j.val ↔ (A (σ i)).testBit (σ j).val) ∧
      ∀ i, I.e i = e (σ i)

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

def maskOf (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (e : Fin 10 → Fin 22) (i : Fin 10) : ℕ :=
  ∑ x ∈ (univ.filter fun j : Fin 10 => G.Adj (e i) (e j)).map Fin.valEmbedding, 2 ^ x

theorem testBit_sum_two_pow (s : Finset ℕ) (k : ℕ) : (∑ x ∈ s, 2 ^ x).testBit k = true ↔ k ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow]

theorem testBit_maskOf (e : Fin 10 → Fin 22) (i j : Fin 10) : (maskOf G e i).testBit j.val ↔ G.Adj (e i) (e j) := by
  unfold maskOf
  rw [testBit_sum_two_pow]
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply]
  exact ⟨fun ⟨a, h, e'⟩ => Fin.ext e' ▸ h, fun h => ⟨j, h, rfl⟩⟩

theorem exists_frame {u : Fin 22} (hu : G.degree u = 10) (e : Fin 10 → Fin 22) (hinj : Function.Injective e)
    (hadj : ∀ i, G.Adj u (e i)) : ∃ t, Frame G u e t := by
  have hcS : (G.neighborFinset u).card = 10 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hu]
  set T := univ.filter fun w => w ≠ u ∧ ¬ G.Adj u w with hT
  have hcT : T.card = 11 := by
    have h1 : T = univ \ insert u (G.neighborFinset u) := by
      ext w; simp [T, SimpleGraph.mem_neighborFinset]
    have h2 : u ∉ G.neighborFinset u := by simp
    rw [h1, card_sdiff_of_subset (subset_univ _), card_insert_of_notMem h2, hcS]; rfl
  let t := T.orderEmbOfFin hcT
  refine ⟨t, hinj, hadj, fun w hw => ?_, t.injective, fun w => ?_, fun w => ?_⟩
  ·
    have himg : (univ.image e) = G.neighborFinset u := by
      apply eq_of_subset_of_card_le
      · intro x hx; obtain ⟨i, -, rfl⟩ := mem_image.1 hx; simpa using hadj i
      · rw [hcS, card_image_of_injective _ hinj]; simp
    have : w ∈ univ.image e := by rw [himg]; simpa using hw
    obtain ⟨i, -, rfl⟩ := mem_image.1 this
    exact ⟨i, rfl⟩
  · have hmem : t w ∈ T := T.orderEmbOfFin_mem hcT w
    rw [hT, mem_filter] at hmem; exact hmem.2.1
  · have hmem : t w ∈ T := T.orderEmbOfFin_mem hcT w
    rw [hT, mem_filter] at hmem; exact hmem.2.2

theorem real_frame {u : Fin 22} {e : Fin 10 → Fin 22} {t : Fin 11 → Fin 22} (F : Frame G u e t) (hG : Valid G)
    (hdeg : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) {I : Inst}
    (hm : ∀ i j : Fin 10, (I.adj i).testBit j.val ↔ G.Adj (e i) (e j)) (hlab : ∀ i, I.e i + G.degree (e i) = 10) :
    Real I (cfgOf G e t) := by
  have iso := iso_graphOf F hm
  refine ⟨valid_iso iso hG, fun v => by rw [degree_iso iso]; exact hdeg _, fun i => ?_⟩
  rw [degR_iso iso, psi_apply, psiF_sv, LeapsInBounds.Proofs.BookRamseyGen.degree_card]
  have := hlab i; unfold Inst.d; push_cast [show I.e i ≤ 10 by omega]; omega

theorem wf_frame {u : Fin 22} {e : Fin 10 → Fin 22} {t : Fin 11 → Fin 22} (F : Frame G u e t) (hG : Valid G)
    (hdeg : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) {I : Inst}
    (hm : ∀ i j : Fin 10, (I.adj i).testBit j.val ↔ G.Adj (e i) (e j)) (hlab : ∀ i, I.e i + G.degree (e i) = 10)
    (hf : I.fact = 0) (hp : I.pet = false) : WF I := by
  have hr := real_frame F hG hdeg hm hlab
  have hH : ∀ i j, j ∈ I.H i ↔ G.Adj (e i) (e j) := fun i j => by
    simp only [Inst.H, setOf, mem_filter, mem_univ, true_and]; exact hm i j
  refine ⟨fun i h => G.irrefl ((hH i i).1 h), fun i j => by rw [hH, hH]; exact G.adj_comm _ _,
    fun i => by have := hlab i; have := (hdeg (e i)).1; omega, fun i => ?_, by omega, by simp [hf, hp],
    fun h => by simp [hp] at h⟩

  have hh : I.h i ≤ 3 := by
    by_contra hc
    have hc' : 4 ≤ (I.H i).card := by unfold Inst.h at hc; omega
    obtain ⟨s, hs, hsc⟩ := exists_subset_card_eq hc'
    apply hG.1
    refine ⟨u, e i, F.eadj i, s.map ⟨e, F.einj⟩, by rw [card_map, hsc], fun w hw => ?_⟩
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hw
    exact ⟨F.eadj j, (hH i j).1 (hs hj)⟩
  have hd1 := hlab i
  have hd2 := hdeg (e i)
  unfold Inst.c Inst.d
  constructor <;> push_cast [show I.e i ≤ 10 by omega] <;> omega

theorem shapeCover_of (L : List Inst) (hk : KernCoverSpec L) : ShapeCoverSpec L := by
  intro G _ hG hdeg u hu e₀ hinj hadj
  obtain ⟨t, F⟩ := exists_frame hu e₀ hinj hadj
  have hm : ∀ i j : Fin 10, ((inst0 (maskOf G e₀) fun i => 10 - G.degree (e₀ i)).adj i).testBit j.val ↔
      G.Adj (e₀ i) (e₀ j) := fun i j => testBit_maskOf e₀ i j
  have hlab : ∀ i, (inst0 (maskOf G e₀) fun i => 10 - G.degree (e₀ i)).e i + G.degree (e₀ i) = 10 := fun i => by
    have := (hdeg (e₀ i)).2; simp only [inst0]; omega
  obtain ⟨σ, I, hI, h1, h2⟩ := hk _ _ (wf_frame F hG hdeg hm hlab rfl rfl) ⟨_, real_frame F hG hdeg hm hlab⟩
  refine ⟨σ, I, hI, fun i j => (h1 i j).trans (testBit_maskOf e₀ (σ i) (σ j)), fun i => ?_⟩
  rw [h2 i]; have := (hdeg (e₀ (σ i))).2; omega

theorem cover_of_kern (L : List Inst) (hk : KernCoverSpec L) (hfc : FactCodeOK L) : CoverSpec L :=
  cover_of L (shapeCover_of L hk) hfc

end LeapsInBounds.Proofs.BookRamsey4722.Ten
