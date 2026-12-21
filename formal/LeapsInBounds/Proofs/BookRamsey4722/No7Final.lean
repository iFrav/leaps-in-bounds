module

public import LeapsInBounds.Proofs.BookRamsey4722.No7Graph
public import LeapsInBounds.Proofs.BookRamsey4722.No7QBitAll
public import LeapsInBounds.Proofs.BookRamsey4722.No7QBitSound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

namespace No7

theorem no_wit (W : Wit) : False := by
  obtain ⟨W', hW'⟩ := Wit.normal_form W
  obtain ⟨c, hc, h⟩ := W'.srch_true hW'
  have hq := No7D.TGn_chkQ hc
  unfold No7D.chkQ at hq
  rw [No7D.force_eq, h] at hq
  exact Bool.false_ne_true hq

theorem no_degree_7' (hG : Valid G) (h : ∀ v, 7 ≤ G.degree v ∧ G.degree v ≤ 10) (v : Fin 22) : 8 ≤ G.degree v := by
  by_contra hv
  have hv7 : G.degree v = 7 := by have := (h v).1; omega
  exact no_wit (witOf hG h hv7)

end No7

end LeapsInBounds.Proofs.BookRamsey4722
