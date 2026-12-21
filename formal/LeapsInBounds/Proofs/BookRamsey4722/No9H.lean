module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Wit
public import LeapsInBounds.Proofs.BookRamsey4722.L2

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9

open Finset

namespace Wit9

variable (W : Wit9)

def H : SimpleGraph (Fin 9) where
  Adj i j := j ∈ W.A i
  symm := ⟨fun i j h => (W.hAsymm i j).1 h⟩
  loopless := ⟨fun i h => W.hAirr i h⟩

instance : DecidableRel W.H.Adj := fun i j => inferInstanceAs (Decidable (j ∈ W.A i))

theorem H_adj (i j : Fin 9) : W.H.Adj i j ↔ j ∈ W.A i := Iff.rfl

def pre {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : Finset (Fin n) := univ.filter fun j => σ j ∈ s

theorem mem_pre {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) (j : Fin n) : j ∈ pre σ s ↔ σ j ∈ s := by
  simp [pre]

theorem pre_eq_map {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    pre σ s = s.map σ.symm.toEmbedding := by
  ext j; rw [mem_pre, mem_map_equiv, Equiv.symm_symm]

theorem card_pre {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) : (pre σ s).card = s.card := by
  rw [pre_eq_map, card_map]

theorem pre_inter {n : ℕ} (σ : Equiv.Perm (Fin n)) (s t : Finset (Fin n)) :
    pre σ (s ∩ t) = pre σ s ∩ pre σ t := by
  ext j; simp [mem_pre]

def relabel (σ : Equiv.Perm (Fin 9)) : Wit9 where
  q i := W.q (σ i)
  A i := pre σ (W.A (σ i))
  X i := W.X (σ i)
  Y := W.Y
  D i j := W.D (σ i) (σ j)
  hq := by rw [Equiv.sum_comp σ W.q]; exact W.hq
  hAsymm i j := by rw [mem_pre, mem_pre]; exact W.hAsymm _ _
  hAirr i := by rw [mem_pre]; exact W.hAirr _
  hAcard i := by rw [card_pre]; exact W.hAcard _
  hX i := W.hX _
  hcol w := by
    have e : (univ.filter fun i => w ∈ W.X (σ i)) = pre σ (univ.filter fun i => w ∈ W.X i) := by
      ext j; simp [mem_pre]
    rw [e, card_pre]; exact W.hcol w
  hYirr := W.hYirr
  hYsymm := W.hYsymm
  hYcard := W.hYcard
  hDsymm i j := W.hDsymm _ _
  hDdiag i := W.hDdiag _
  hDle i := by
    have e : ∑ j, W.D (σ i) (σ j) = ∑ j, W.D (σ i) j := Equiv.sum_comp σ (W.D (σ i))
    rw [e]; exact W.hDle _
  hSS i j hij := by
    have hne : σ i ≠ σ j := σ.injective.ne hij
    rw [← pre_inter, card_pre]
    simp only [mem_pre]
    exact W.hSS _ _ hne
  hST i w := by
    have e : (univ.filter fun j => w ∈ W.X (σ j)) = pre σ (univ.filter fun j => w ∈ W.X j) := by
      ext j; simp [mem_pre]
    rw [e, ← pre_inter, card_pre]
    exact W.hST _ w
  hTT w v hwv := by
    have e : ∀ x : Fin 12, (univ.filter fun j => x ∈ W.X (σ j)) = pre σ (univ.filter fun j => x ∈ W.X j) := by
      intro x; ext j; simp [mem_pre]
    rw [e w, e v, ← pre_inter, card_pre]
    exact W.hTT w v hwv

theorem relabel_H (σ : Equiv.Perm (Fin 9)) : (W.relabel σ).H = L2.rel W.H σ := by
  ext i j
  change j ∈ pre σ (W.A (σ i)) ↔ σ j ∈ W.A (σ i)
  exact mem_pre σ _ j

theorem exists_canon9 : ∃ W' : Wit9, W'.q = W.q ∧ L2.CanonFrom W.q W'.H 0 9 := by
  obtain ⟨σ, hσ, hc⟩ := L2.exists_canon W.q W.H
  refine ⟨W.relabel σ, funext fun i => hσ i, ?_⟩
  rw [relabel_H]; exact hc

end Wit9

end LeapsInBounds.Proofs.BookRamsey4722.No9
