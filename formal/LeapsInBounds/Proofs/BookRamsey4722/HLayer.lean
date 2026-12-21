module

public import LeapsInBounds.Proofs.BookRamsey4722.Compose
public import LeapsInBounds.Proofs.BookRamsey4722.L2Path

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Gen

variable {dP hP cP : ℕ}

theorem pathProp (hc : ∀ v : Fin 10, (fldN cP v : ℤ) = fldN dP v - 1 - fldN hP v) :
    PathProp (dP := dP) (hP := hP) (cP := cP) fun _ _ => True := by
  intro leafOk t i A R s L hit hg hA hR
  obtain ⟨σ, hσ, -, A', R', hA', hR', hl⟩ := genRows_complete hc leafOk t L i A R s hit hA hR hg
  exact ⟨L.relabel σ hσ hc, trivial, A', R', hA', hR', hl⟩

theorem hlayer (hc : ∀ v : Fin 10, (fldN cP v : ℤ) = fldN dP v - 1 - fldN hP v)
    (D : ℕ) (hD : D ≤ 10) (F Lp : List ℕ) (s0 : ℕ)
    (htop : genRows (frontOk F) dP hP cP D 0 0 hP s0 % 2 = 1)
    (hchunk : ∀ k ∈ F, ∃ s, genRows (fun A _ => memN A Lp) dP hP cP (10 - D) D (k / 2 ^ 40) (k % 2 ^ 40) s % 2 = 1)
    (L : LocalH dP hP cP) : ∃ L' : LocalH dP hP cP, ∃ A, Encodes L'.H 10 A ∧ A ∈ Lp := by
  obtain ⟨L', -, h⟩ := leaf_cover _ (fun _ _ _ _ _ => trivial) (pathProp hc) D hD F Lp s0 htop hchunk L
  exact ⟨L', h⟩

end LeapsInBounds.Proofs.BookRamsey4722.Gen
