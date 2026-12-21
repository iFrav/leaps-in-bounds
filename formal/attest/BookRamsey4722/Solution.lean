module

public import LeapsInBounds.Proofs.BookRamsey4722.Upper

/-!
# Solution: R(B_4, B_7) ≤ 22

The Challenge theorem, proved by `LeapsInBounds.Proofs.BookRamsey4722.upper`. The Challenge statement is
`UpperBound 4 7 22` unfolded, so the proof term fits by definitional unfolding (`Match.lean`).
-/

@[expose] public section

namespace BookRamsey4722Challenge

theorem book_ramsey_4_7_upper_22 :
    ∀ G : SimpleGraph (Fin 22),
      (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 22), s.card = 4 ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 22), s.card = 7 ∧ ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) :=
  LeapsInBounds.Proofs.BookRamsey4722.upper

end BookRamsey4722Challenge
