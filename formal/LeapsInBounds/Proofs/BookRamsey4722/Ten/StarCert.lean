module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Interface

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Star

open Finset

variable (I : Inst) (s : State)

theorem unsupp_mono {D D' : Dom} (hD : ∀ v, D' v ⊆ D v) {w : Fin 11} {Y : Finset (Fin 11)}
    (h : Unsupp I s D w Y) : Unsupp I s D' w Y := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, fun Z hZ => h Z (hD v hZ)⟩

theorem del_many (D D' : Dom) (hsub : ∀ w, D' w ⊆ D w)
    (hu : ∀ w, ∀ Y ∈ D w, Y ∉ D' w → Unsupp I s D w Y) (h : SClosed I s D') : SClosed I s D := by
  by_cases heq : ∀ w, D w ⊆ D' w
  · have : D = D' := funext fun w => Subset.antisymm (heq w) (hsub w)
    rw [this]; exact h
  · simp only [not_forall] at heq
    obtain ⟨w, hw⟩ := heq
    obtain ⟨Y, hY, hY'⟩ := not_subset.1 hw
    have hD1 : ∀ u, Function.update D w ((D w).erase Y) u ⊆ D u := fun u => by
      rw [Function.update_apply]; split_ifs with hu
      · subst hu; exact erase_subset _ _
      · exact Subset.rfl
    refine SClosed.del D w Y hY (hu w Y hY hY') ?_
    refine del_many (Function.update D w ((D w).erase Y)) D' (fun u => ?_) (fun u Z hZ hZ' => ?_) h
    · rw [Function.update_apply]; split_ifs with hu
      · subst hu; intro Z hZ; exact mem_erase.2 ⟨fun e => hY' (e ▸ hZ), hsub u hZ⟩
      · exact hsub u
    · exact unsupp_mono I s hD1 (hu u Z (hD1 u hZ) hZ')
termination_by ∑ w, (D w \ D' w).card
decreasing_by
  refine Finset.sum_lt_sum (fun u _ => card_le_card (sdiff_subset_sdiff (hD1 u) Subset.rfl)) ⟨w, mem_univ _, ?_⟩
  refine card_lt_card ⟨sdiff_subset_sdiff (hD1 w) Subset.rfl, fun hc => ?_⟩
  have : Y ∈ Function.update D w ((D w).erase Y) w \ D' w := hc (mem_sdiff.2 ⟨hY, hY'⟩)
  simp at this

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Star
