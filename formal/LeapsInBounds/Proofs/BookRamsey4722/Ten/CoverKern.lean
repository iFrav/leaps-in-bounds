module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverRelabel

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open Finset

set_option linter.concreteInstances false

def LabelCoverOK (L : List Inst) (H : Fin 10 → ℕ) : Prop :=
  ∀ e : Fin 10 → ℕ, WF (inst0 H e) → (∃ cfg, Real (inst0 H e) cfg) →
    ∃ σ : Equiv.Perm (Fin 10), ∃ I ∈ L, (∀ i j : Fin 10, (I.adj i).testBit j.val ↔ (H (σ i)).testBit (σ j).val) ∧
      ∀ i, I.e i = e (σ i)

def RepCoverSpec (R : List (Fin 10 → ℕ)) : Prop :=
  ∀ A e : Fin 10 → ℕ, WF (inst0 A e) → (∃ cfg, Real (inst0 A e) cfg) →
    ∃ σ : Equiv.Perm (Fin 10), ∃ H ∈ R, ∀ i j : Fin 10, (H i).testBit j.val ↔ (A (σ i)).testBit (σ j).val

theorem kern_of_reps (L : List Inst) (R : List (Fin 10 → ℕ)) (hR : RepCoverSpec R)
    (hB : ∀ H ∈ R, LabelCoverOK L H) : KernCoverSpec L := by
  intro A e hw ⟨cfg, hr⟩
  obtain ⟨σ, H, hH, hbits⟩ := hR A e hw ⟨cfg, hr⟩
  obtain ⟨A', hA', hw', cfg', hr'⟩ := relabel hw hr σ
  have hc : ∀ i j : Fin 10, (A' i).testBit j.val ↔ (H i).testBit j.val := fun i j => by
    simp only [inst0] at hA'; rw [hA' i j, hbits i j]
  have hcg := inst0_congr (e := fun i => e (σ i)) hc
  have hw'' : WF (inst0 H fun i => e (σ i)) := hcg.1.1 (by simpa [inst0] using hw')
  have hr'' : Real (inst0 H fun i => e (σ i)) cfg' := (hcg.2 cfg').1 (by simpa [inst0] using hr')
  obtain ⟨τ, I, hI, h1, h2⟩ := hB H hH _ hw'' ⟨cfg', hr''⟩
  refine ⟨τ.trans σ, I, hI, fun i j => ?_, fun i => ?_⟩
  · rw [h1 i j, hbits]; rfl
  · rw [h2 i]; rfl

end LeapsInBounds.Proofs.BookRamsey4722.Ten
