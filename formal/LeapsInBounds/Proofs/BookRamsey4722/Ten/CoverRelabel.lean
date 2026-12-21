module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverLocal

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

variable {I : Inst} {cfg : Cfg}

theorem frame_sv (σ : Equiv.Perm (Fin 10)) : Frame (graphOf I cfg) 0 (fun i => sv (σ i)) tv := by
  refine ⟨fun a b h => σ.injective (sv_inj.1 h), fun i => adj_zero_sv (σ i), fun w hw => ?_,
    fun a b h => tv_inj.1 h, tv_ne_zero, not_adj_zero_tv⟩
  rcases cases22 w with rfl | ⟨k, rfl⟩ | ⟨v, rfl⟩
  · exact absurd hw ((graphOf I cfg).irrefl)
  · exact ⟨σ.symm k, by simp⟩
  · exact absurd hw (not_adj_zero_tv v)

theorem relabel (hI : WF I) (hr : Real I cfg) (σ : Equiv.Perm (Fin 10)) :
    ∃ A' : Fin 10 → ℕ, (∀ i j : Fin 10, (A' i).testBit j.val ↔ (I.adj (σ i)).testBit (σ j).val) ∧
      WF (inst0 A' fun i => I.e (σ i)) ∧ ∃ cfg', Real (inst0 A' fun i => I.e (σ i)) cfg' := by
  have F := frame_sv (I := I) (cfg := cfg) σ
  have hdeg : ∀ v, 8 ≤ (graphOf I cfg).degree v ∧ (graphOf I cfg).degree v ≤ 10 := hr.2.1
  have hm : ∀ i j : Fin 10, ((inst0 (maskOf (graphOf I cfg) fun i => sv (σ i)) fun i => I.e (σ i)).adj i).testBit j.val ↔
      (graphOf I cfg).Adj (sv (σ i)) (sv (σ j)) := fun i j => testBit_maskOf _ i j
  have hlab : ∀ i, (inst0 (maskOf (graphOf I cfg) fun i => sv (σ i)) fun i => I.e (σ i)).e i + (graphOf I cfg).degree (sv (σ i)) = 10 :=
    fun i => by
      have h1 := hr.2.2 (σ i)
      rw [LeapsInBounds.Proofs.BookRamseyGen.degree_card] at h1
      have h2 := hI.2.2.1 (σ i)
      simp only [inst0, Inst.d] at h1 ⊢
      push_cast [show I.e (σ i) ≤ 10 by omega] at h1
      omega
  refine ⟨maskOf (graphOf I cfg) fun i => sv (σ i), fun i j => ?_, wf_frame F hr.1 hdeg hm hlab rfl rfl,
    ⟨_, real_frame F hr.1 hdeg hm hlab⟩⟩
  rw [testBit_maskOf, adj_sv_sv hI]
  simp [Inst.H, setOf]

theorem inst0_H {A A' e : Fin 10 → ℕ} (h : ∀ i j : Fin 10, (A i).testBit j.val ↔ (A' i).testBit j.val) :
    (inst0 A e).H = (inst0 A' e).H := by
  funext i
  exact Finset.filter_congr fun j _ => h i j

theorem inst0_congr {A A' e : Fin 10 → ℕ} (h : ∀ i j : Fin 10, (A i).testBit j.val ↔ (A' i).testBit j.val) :
    (WF (inst0 A e) ↔ WF (inst0 A' e)) ∧ ∀ cfg, (Real (inst0 A e) cfg ↔ Real (inst0 A' e) cfg) := by
  have hH := inst0_H (e := e) h
  have hg : ∀ cfg, graphOf (inst0 A e) cfg = graphOf (inst0 A' e) cfg := fun cfg => by
    ext a b; simp only [graphOf, rel]; rw [hH]
  constructor
  · simp only [WF, Inst.c, Inst.h, Inst.d, hH]; rfl
  · intro cfg
    have i1 : IsoBy (graphOf (inst0 A e) cfg) (graphOf (inst0 A' e) cfg) (Equiv.refl _) := fun a b => by
      rw [hg]; rfl
    have i2 : IsoBy (graphOf (inst0 A' e) cfg) (graphOf (inst0 A e) cfg) (Equiv.refl _) := fun a b => by
      rw [hg]; rfl
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨valid_iso i2 h1, fun v => by rw [degree_iso i2]; exact h2 v, fun i => by rw [degR_iso i2]; exact h3 i⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨valid_iso i1 h1, fun v => by rw [degree_iso i1]; exact h2 v, fun i => by rw [degR_iso i1]; exact h3 i⟩

end LeapsInBounds.Proofs.BookRamsey4722.Ten
