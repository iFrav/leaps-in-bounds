module

public import LeapsInBounds.Proofs.BookRamsey4722.TGlue
public import LeapsInBounds.Proofs.BookRamsey4722.HLayer

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.TGlue

open LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.Proofs.BookRamsey4722.Gen
  LeapsInBounds.Proofs.BookRamsey4722.L2 Finset

set_option linter.concreteInstances false

variable {dP hP cP : ℕ}

theorem leaf_perm (hc : ∀ v : Fin 10, (fldN cP v : ℤ) = fldN dP v - 1 - fldN hP v) (Hd : HData dP hP cP)
    (L : LocalH dP hP cP) :
    ∃ σ : Equiv.Perm (Fin 10), TypePres (typ dP hP) σ ∧
      ∃ A, Encodes (fun a b => L.H (σ a) (σ b)) 10 A ∧ A ∈ Hd.Lp := by
  have hD := Hd.hD
  obtain ⟨σ1, hσ1, -, A1, R1, hA1, hR1, hF⟩ :=
    genRows_complete hc (frontOk Hd.F) Hd.D L 0 0 hP Hd.s0 (by omega) (encodes_zero L.H) (encodesR_zero L.H)
      Hd.htop
  obtain ⟨hmem, e1, e2⟩ := frontOk_spec hF
  obtain ⟨s, hs⟩ := Hd.hchunk _ hmem
  rw [e1, e2] at hs
  simp only [zero_add] at hA1 hR1
  obtain ⟨σ2, hσ2, -, A2, R2, hA2, -, hl⟩ :=
    genRows_complete hc _ (10 - Hd.D) (L.relabel σ1 hσ1 hc) Hd.D A1 R1 s (by omega) hA1 hR1 hs
  refine ⟨σ1 * σ2, typePres_mul _ hσ1 hσ2, A2, ?_, (memN_iff _ _).1 hl⟩
  rw [show Hd.D + (10 - Hd.D) = 10 by omega] at hA2
  exact hA2

theorem theorem_T_of (HD : ∀ key ∈ P552, HData (pD key) (pH key) (pC key))
    (CE : ∀ key (hk : key ∈ P552), ∀ A ∈ (HD key hk).Lp, CensusExcl (pD key) (pH key) A)
    {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj] (hG : Valid G) (h : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10)
    (u : Fin 22) (hu : G.degree u = 10) : False := by
  obtain ⟨u0, hu0⟩ := exists_extremalRoot (G := G) ⟨u, by simp [degree_card, hu]⟩
  have hk := profile_cover hG h u0 hu0.1
  obtain ⟨e, hinj, he, hsurj, hd, hh, hc, hdr⟩ := sorted_labelling hG h u0 hu0.1 hk
  have hc' : ∀ v : Fin 10, (fldN (pC (keyOf (profN G u0))) v : ℤ) =
      fldN (pD (keyOf (profN G u0))) v - 1 - fldN (pH (keyOf (profN G u0))) v := fun v => by
    rw [hc v, hd v, hh v]
  obtain ⟨σ, hσ, A, hA, hmem⟩ :=
    leaf_perm hc' (HD _ hk) (localOf hG u0 hu0.1 e hinj he hsurj _ _ _ hd hh hc hdr)
  refine CE _ hk A hmem G hG h u0 hu0 (fun v => e (σ v)) (hinj.comp σ.injective) (fun v => he (σ v))
    (fun w hw => ?_) (fun v => ?_) (fun v => ?_) hA
  · obtain ⟨v, rfl⟩ := hsurj w hw; exact ⟨σ.symm v, by simp⟩
  · rw [← hd (σ v), typePres_d hσ v]
  · rw [← hh (σ v), typePres_h hσ v]

end LeapsInBounds.Proofs.BookRamsey4722.TGlue
