module

public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.Top
public import LeapsInBounds.Proofs.BookRamsey4722.No7Final
public import LeapsInBounds.Proofs.BookRamsey4722.No9Main
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.Final
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverRep
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelAll

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722

def TheoremT : Prop :=
  ∀ (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj], Valid G →
    (∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) → ∀ u, G.degree u = 10 → False

def NoRegular9 : Prop :=
  ∀ (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj], Valid G → (∀ v, G.degree v = 9) → False

theorem noRegular9 : NoRegular9 := fun _ _ hG h => No9.no_regular_9 hG h

theorem upper_of (hT : TheoremT) : LeapsInBounds.BookRamsey.UpperBound 4 7 22 :=
  Earlier.upper ⟨fun _ _ hG h v => No7.no_degree_7' hG h v, hT, noRegular9⟩

theorem theoremT : TheoremT :=
  Ten.Chunk.Final.theorem_T_ten_final (Ten.cover_L' Ten.Tabs.labels_all)

theorem upper : LeapsInBounds.BookRamsey.UpperBound 4 7 22 :=
  upper_of theoremT

end LeapsInBounds.Proofs.BookRamsey4722
