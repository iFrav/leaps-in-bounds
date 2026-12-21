module

public import LeapsInBounds.Proofs.BookRamsey4722.TAssembly

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.TGlue

open LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.Proofs.BookRamsey4722.Gen
  LeapsInBounds.Proofs.BookRamsey4722.L2 Finset

set_option linter.concreteInstances false

variable (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]

def redDef (u : Fin 22) : ℤ := ∑ w, ar G u w * (3 - cRR G u w)

def triN (u : Fin 22) : ℤ :=
  ∑ a, ∑ b, ∑ c, ar G u a * ar G u b * ar G u c * ar G a b * ar G b c * ar G c a

def quadN (u : Fin 22) : ℤ :=
  ∑ a, ∑ b, ∑ c, ∑ d, (if a = c ∨ b = d then 0 else 1) *
    (ar G u a * ar G u b * ar G u c * ar G u d * ar G a b * ar G b c * ar G c d * ar G d a)

def n8N (u : Fin 22) : ℤ := ∑ w, ar G u w * (if degR G w = 8 then 1 else 0)

def lexKey (u : Fin 22) : Lex (ℤ × Lex (ℤ × Lex (ℤ × Lex (ℤ × ℤ)))) :=
  toLex (omega G u, toLex (redDef G u, toLex (triN G u, toLex (quadN G u, n8N G u))))

def IsLexRoot (u : Fin 22) : Prop := degR G u = 10 ∧ ∀ v, degR G v = 10 → lexKey G v ≤ lexKey G u

variable {G}

theorem exists_lexRoot (h : ∃ v, degR G v = 10) : ∃ u, IsLexRoot G u := by
  obtain ⟨v, hv⟩ := h
  have hne : (V10 G).Nonempty := ⟨v, by simp [V10, hv]⟩
  obtain ⟨u, hu, hmax⟩ := exists_max_image (V10 G) (lexKey G) hne
  exact ⟨u, by simpa [V10] using hu, fun w hw => hmax w (by simp [V10, hw])⟩

theorem IsLexRoot.extremal {u : Fin 22} (h : IsLexRoot G u) : IsExtremalRoot G u := by
  refine ⟨h.1, fun v hv => ?_⟩
  have := h.2 v hv
  unfold lexKey at this
  rcases Prod.Lex.le_iff.1 this with h1 | ⟨h1, -⟩
  · exact h1.le
  · exact h1.le

def CensusExcl' (dP hP A : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj], Valid G → (∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) →
    ∀ u, IsLexRoot G u → ∀ e : Fin 10 → Fin 22, Function.Injective e → (∀ v, G.Adj u (e v)) →
      (∀ w, G.Adj u w → ∃ v, e v = w) →
      (∀ v : Fin 10, (fldN dP v : ℤ) = degR G (e v)) → (∀ v : Fin 10, (fldN hP v : ℤ) = hS G u (e v)) →
      Encodes (fun a b => G.Adj (e a) (e b)) 10 A → False

theorem CensusExcl.lex {dP hP A : ℕ} (h : CensusExcl dP hP A) : CensusExcl' dP hP A :=
  fun G _ hG hd u hu => h G hG hd u hu.extremal

theorem theorem_T_of' (HD : ∀ key ∈ P552, HData (pD key) (pH key) (pC key))
    (CE : ∀ key (hk : key ∈ P552), ∀ A ∈ (HD key hk).Lp, CensusExcl' (pD key) (pH key) A)
    {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj] (hG : Valid G) (h : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10)
    (u : Fin 22) (hu : G.degree u = 10) : False := by
  obtain ⟨u0, hu0⟩ := exists_lexRoot (G := G) ⟨u, by simp [degree_card, hu]⟩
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
