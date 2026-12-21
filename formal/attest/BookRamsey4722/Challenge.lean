module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card

/-!
# Challenge: R(B_4, B_7) ≤ 22

Every graph on 22 vertices contains the book `B_4` (an edge with 4 common neighbours), or its complement contains
the book `B_7`. This is `LeapsInBounds.BookRamsey.UpperBound 4 7 22` with `UpperBound` and `HasBook` of
`formal/LeapsInBounds/Statements/BookRamsey.lean` unfolded into Mathlib's definitions, so the two match by `Iff.rfl`
(`Match.lean`). The file imports only Mathlib and defines nothing.
-/

@[expose] public section

namespace BookRamsey4722Challenge

theorem book_ramsey_4_7_upper_22 :
    ∀ G : SimpleGraph (Fin 22),
      (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 22), s.card = 4 ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
      (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 22), s.card = 7 ∧ ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w) := by
  sorry

end BookRamsey4722Challenge
