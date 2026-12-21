module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.TabsMask
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.AutsCheck

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

open Rows Finset LeapsInBounds.Proofs.BookRamsey4722.Ten

def autsOf (auts : List (List Nat)) : List (Fin 10 → Fin 10) :=
  auts.map fun σ i => ⟨σ.getD i 0 % 10, Nat.mod_lt _ (by decide)⟩

theorem aut_sound {rows : List Rw} {e : List Nat} {fact : Nat} {σ : List Nat} (h : autOK rows e σ = true) :
    let τ : Fin 10 → Fin 10 := fun i => ⟨σ.getD i 0 % 10, Nat.mod_lt _ (by decide)⟩
    Function.Bijective τ ∧ (∀ i j, (τ j ∈ (instOf rows e fact).H (τ i) ↔ j ∈ (instOf rows e fact).H i)) ∧
      ∀ i, (instOf rows e fact).e (τ i) = (instOf rows e fact).e i := by
  intro τ
  have hA := (all10_iff _).1 h
  have hpart : ∀ i < 10, σ.getD i 0 < 10 ∧ e.getD (σ.getD i 0) 0 = e.getD i 0 ∧
      ∀ j < 10, (i = j ∨ σ.getD i 0 ≠ σ.getD j 0) ∧
        bit (rowAt rows (σ.getD i 0)).a (σ.getD j 0) = bit (rowAt rows i).a j := by
    intro i hi
    have := hA i hi
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, all10_iff, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at this
    obtain ⟨⟨h1, h2⟩, h3⟩ := this
    refine ⟨h1, h2, fun j hj => ?_⟩
    obtain ⟨h4, h5⟩ := h3 j hj
    refine ⟨?_, h5⟩
    rcases h4 with h4 | h4
    · exact Or.inl h4
    · exact Or.inr (Nat.ne_of_beq_eq_false h4)
  have hτ : ∀ i : Fin 10, (τ i).val = σ.getD i 0 := fun i => Nat.mod_eq_of_lt (hpart i i.isLt).1
  refine ⟨?_, fun i j => ?_, fun i => ?_⟩
  · apply Finite.injective_iff_bijective.mp
    intro i j hij
    have hv : σ.getD i 0 = σ.getD j 0 := by rw [← hτ i, ← hτ j, hij]
    rcases ((hpart i i.isLt).2.2 j j.isLt).1 with h | h
    · exact Fin.ext h
    · exact absurd hv h
  · have hb := ((hpart i i.isLt).2.2 j j.isLt).2
    rw [bit_eq, bit_eq, ← hτ i, ← hτ j] at hb
    change τ j ∈ (setOf (rowAt rows (τ i)).a : Finset (Fin 10)) ↔ j ∈ (setOf (rowAt rows i).a : Finset (Fin 10))
    rw [mem_setOf, mem_setOf, hb]
  · change e.getD (τ i).val 0 = e.getD i 0
    rw [hτ i]; exact (hpart i i.isLt).2.1

theorem auts_sound {rows : List Rw} {e : List Nat} {fact : Nat} {auts : List (List Nat)}
    (h : autsOK rows e auts = true) : AutsOK (instOf rows e fact) (autsOf auts) := by
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hτ
  exact aut_sound (List.all_eq_true.1 h σ hσ)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
