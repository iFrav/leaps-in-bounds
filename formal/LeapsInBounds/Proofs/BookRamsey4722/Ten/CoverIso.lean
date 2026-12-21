module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Interface

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.BookRamsey LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.Proofs.BookRamsey4722.TGlue Finset

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

variable {G G' : SimpleGraph (Fin 22)} [DecidableRel G.Adj] [DecidableRel G'.Adj]

def IsoBy (G' G : SimpleGraph (Fin 22)) (ψ : Fin 22 ≃ Fin 22) : Prop := ∀ a b, G'.Adj a b ↔ G.Adj (ψ a) (ψ b)

variable {ψ : Fin 22 ≃ Fin 22}

theorem ar_iso (h : IsoBy G' G ψ) (a b : Fin 22) : ar G' a b = ar G (ψ a) (ψ b) := by
  simp only [ar, h a b]

theorem degR_iso (h : IsoBy G' G ψ) (a : Fin 22) : degR G' a = degR G (ψ a) := by
  unfold degR
  exact Fintype.sum_equiv ψ _ _ fun b => ar_iso h a b

theorem cRR_iso (h : IsoBy G' G ψ) (a b : Fin 22) : cRR G' a b = cRR G (ψ a) (ψ b) := by
  unfold cRR
  exact Fintype.sum_equiv ψ _ _ fun c => by rw [ar_iso h, ar_iso h]

theorem degree_iso (h : IsoBy G' G ψ) (a : Fin 22) : G'.degree a = G.degree (ψ a) := by
  have := degR_iso h a
  rw [LeapsInBounds.Proofs.BookRamseyGen.degree_card, LeapsInBounds.Proofs.BookRamseyGen.degree_card] at this
  exact_mod_cast this

theorem nbr_iso (h : IsoBy G' G ψ) (a : Fin 22) :
    G.neighborFinset (ψ a) = (G'.neighborFinset a).map ψ.toEmbedding := by
  ext w
  simp only [SimpleGraph.mem_neighborFinset, mem_map_equiv]
  rw [h]; simp

theorem codeg_iso (h : IsoBy G' G ψ) (a b : Fin 22) : codeg G' a b = codeg G (ψ a) (ψ b) := by
  unfold codeg
  rw [nbr_iso h, nbr_iso h, ← map_inter, card_map]

theorem hasBook_iso (h : IsoBy G' G ψ) {k : ℕ} : HasBook G' k → HasBook G k :=
  HasBook.map ψ.toEmbedding fun a b hab => (h a b).1 hab

theorem hasBook_iso_compl (h : IsoBy G' G ψ) {k : ℕ} : HasBook G'ᶜ k → HasBook Gᶜ k :=
  HasBook.map ψ.toEmbedding fun a b hab => by
    simp only [SimpleGraph.compl_adj] at hab ⊢
    exact ⟨fun e => hab.1 (ψ.injective e), fun e => hab.2 ((h a b).2 e)⟩

theorem valid_iso (h : IsoBy G' G ψ) (hG : Valid G) : Valid G' :=
  ⟨fun hb => hG.1 (hasBook_iso h hb), fun hb => hG.2 (hasBook_iso_compl h hb)⟩

theorem factT_iso (h : IsoBy G' G ψ) (hT : FactT G) : FactT G' := by
  intro a b hab hd
  rw [codeg_iso h]
  exact hT _ _ ((h a b).1 hab) (by rw [degree_iso h, degree_iso h] at hd; exact hd)

theorem factD_iso (h : IsoBy G' G ψ) (hD : FactD G) : FactD G' := by
  intro a b hab hd
  rw [codeg_iso h]
  exact hD _ _ ((h a b).1 hab) (by rw [degree_iso h, degree_iso h] at hd; exact hd)

theorem lexKey_iso (h : IsoBy G' G ψ) (a : Fin 22) : lexKey G' a = lexKey G (ψ a) := by
  have hom : omega G' a = omega G (ψ a) := by
    unfold omega
    exact Fintype.sum_equiv ψ _ _ fun b => by rw [ar_iso h, degR_iso h]
  have hrd : redDef G' a = redDef G (ψ a) := by
    unfold redDef
    exact Fintype.sum_equiv ψ _ _ fun b => by rw [ar_iso h, cRR_iso h]
  have htri : triN G' a = triN G (ψ a) := by
    unfold triN
    refine Fintype.sum_equiv ψ _ _ fun b => Fintype.sum_equiv ψ _ _ fun c => Fintype.sum_equiv ψ _ _ fun d => ?_
    simp only [ar_iso h]
  have hquad : quadN G' a = quadN G (ψ a) := by
    unfold quadN
    refine Fintype.sum_equiv ψ _ _ fun b => Fintype.sum_equiv ψ _ _ fun c => Fintype.sum_equiv ψ _ _ fun d =>
      Fintype.sum_equiv ψ _ _ fun e => ?_
    simp only [ar_iso h, ψ.injective.eq_iff]
  have hn8 : n8N G' a = n8N G (ψ a) := by
    unfold n8N
    exact Fintype.sum_equiv ψ _ _ fun b => by rw [ar_iso h, degR_iso h]
  unfold lexKey
  rw [hom, hrd, htri, hquad, hn8]

theorem isLexRoot_iso (h : IsoBy G' G ψ) {a : Fin 22} (hl : IsLexRoot G (ψ a)) : IsLexRoot G' a := by
  refine ⟨by rw [degR_iso h]; exact hl.1, fun v hv => ?_⟩
  rw [lexKey_iso h, lexKey_iso h]
  exact hl.2 _ (by rw [← degR_iso h]; exact hv)

end LeapsInBounds.Proofs.BookRamsey4722.Ten
