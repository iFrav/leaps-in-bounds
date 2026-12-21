import LeapsInBounds.Statements.BookRamsey
import LeapsInBounds.Proofs.BookRamsey4722.Upper

/-! The Challenge statement is the trusted statement by `Iff.rfl`, and the assembled proof has the Challenge type.
Run from `formal/`: `lake env lean attest/BookRamsey4722/Match.lean`. -/

/-- The Challenge's type, copied verbatim from `Challenge.lean`. -/
abbrev ChallengeType : Prop :=
  ∀ G : SimpleGraph (Fin 22),
    (∃ u v, G.Adj u v ∧ ∃ s : Finset (Fin 22), s.card = 4 ∧ ∀ w ∈ s, G.Adj u w ∧ G.Adj v w) ∨
    (∃ u v, Gᶜ.Adj u v ∧ ∃ s : Finset (Fin 22), s.card = 7 ∧ ∀ w ∈ s, Gᶜ.Adj u w ∧ Gᶜ.Adj v w)

theorem match_iff : LeapsInBounds.BookRamsey.UpperBound 4 7 22 ↔ ChallengeType := Iff.rfl

/-- The assembled proof at the Challenge type. -/
theorem solution : ChallengeType :=
  LeapsInBounds.Proofs.BookRamsey4722.upper

#print axioms match_iff
#print axioms solution
