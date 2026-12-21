module

public import LeapsInBounds.Proofs.BookRamsey4722.LocalH

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Gen

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

def Tset (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u : Fin 22) : Finset (Fin 22) :=
  univ.filter fun w => w ≠ u ∧ ¬ G.Adj u w

theorem ab_eq (u w : Fin 22) : ab G u w = if w ∈ Tset G u then 1 else 0 := by
  simp only [ab, ar, Tset, mem_filter, mem_univ, true_and]
  by_cases hw : w = u
  · subst hw; simp
  · by_cases h : G.Adj u w <;> simp [hw, h]

theorem card_Tset (u : Fin 22) (hu : degR G u = 10) : (Tset G u).card = 11 := by
  have h1 : ((Tset G u).card : ℤ) = ∑ w, ab G u w := by
    unfold Tset; rw [natCast_card_filter]
    exact sum_congr rfl fun w _ => by rw [ab_eq]; simp [Tset]
  have h2 : ∑ w, ab G u w = ∑ w : Fin 22, (if w = u then (0 : ℤ) else 1) - degR G u := by
    rw [degR, ← sum_sub_distrib]; rfl
  have h3 : ∑ w : Fin 22, (if w = u then (0 : ℤ) else 1) = 21 := by
    have e : ∀ w : Fin 22, (if w = u then (0 : ℤ) else 1) = 1 - if w = u then 1 else 0 := fun w => by
      split_ifs <;> simp
    rw [sum_congr rfl fun w _ => e w, sum_sub_distrib]
    simp
  omega

theorem sum_label (u : Fin 22) (e : Fin 10 → Fin 22) (hinj : Function.Injective e) (he : ∀ v, G.Adj u (e v))
    (hsurj : ∀ w, G.Adj u w → ∃ v, e v = w) (f : Fin 22 → ℤ) : ∑ b, f (e b) = ∑ w, ar G u w * f w := by
  have himg : univ.image e = univ.filter (G.Adj u ·) := by
    ext w; simp only [mem_image, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨v, hv⟩ => hv ▸ he v, fun h => hsurj w h⟩
  calc ∑ b, f (e b) = ∑ w ∈ univ.image e, f w := (sum_image fun a _ b _ h => hinj h).symm
    _ = ∑ w, ar G u w * f w := by
      rw [himg, sum_filter]; exact sum_congr rfl fun w _ => by simp only [ar]; split_ifs <;> simp

def localOf (hG : Valid G) (u : Fin 22) (hu : degR G u = 10) (e : Fin 10 → Fin 22)
    (hinj : Function.Injective e) (he : ∀ v, G.Adj u (e v)) (hsurj : ∀ w, G.Adj u w → ∃ v, e v = w)
    (dP hP cP : ℕ) (hd : ∀ v : Fin 10, (fldN dP v : ℤ) = degR G (e v))
    (hh : ∀ v : Fin 10, (fldN hP v : ℤ) = hS G u (e v))
    (hc : ∀ v : Fin 10, (fldN cP v : ℤ) = degR G (e v) - 1 - hS G u (e v))
    (hdr : ∀ v : Fin 10, 8 ≤ fldN dP v ∧ fldN dP v ≤ 10) : LocalH dP hP cP where
  H a b := G.Adj (e a) (e b)
  symm a b h := h.symm
  irrefl a := G.irrefl
  deg v := by
    have : ((univ.filter fun b => G.Adj (e v) (e b)).card : ℤ) = hS G u (e v) := by
      rw [natCast_card_filter, hS]
      have := sum_label u e hinj he hsurj (fun w => ar G (e v) w)
      simp only [ar] at this ⊢
      rw [this]; exact sum_congr rfl fun w _ => by ring
    exact_mod_cast this.trans (hh v).symm
  T := {w // w ∈ Tset G u}
  cardT := by rw [Fintype.card_coe, card_Tset u hu]
  X v := (univ.filter fun w => G.Adj (e v) w).subtype (· ∈ Tset G u)
  cross v := by
    rw [card_subtype, filter_filter]
    have hs := sum_split (G := G) u (fun w => ar G (e v) w)
    have hu' : ar G (e v) u = 1 := by simp [ar, G.adj_comm, he v]
    have e1 : ((univ.filter fun w => G.Adj (e v) w ∧ w ∈ Tset G u).card : ℤ) = ∑ w, ab G u w * ar G (e v) w := by
      rw [natCast_card_filter]
      exact sum_congr rfl fun w _ => by rw [ab_eq]; simp only [ar]; split_ifs <;> simp_all
    have e2 : hS G u (e v) = ∑ w, ar G u w * ar G (e v) w := sum_congr rfl fun w _ => by ring
    have := hc v
    rw [degR] at this
    have key : ((univ.filter fun w => G.Adj (e v) w ∧ w ∈ Tset G u).card : ℤ) = (fldN cP v : ℤ) := by
      rw [e1, this]; linarith
    exact_mod_cast key
  pair a b ne := by
    have hab : e a ≠ e b := fun h => ne (hinj h)
    have hx := cross_le hG u (e a) (e b) (he a) (he b) hab
    have hI : ((univ.filter fun w => G.Adj (e a) w).subtype (· ∈ Tset G u) ∩
        (univ.filter fun w => G.Adj (e b) w).subtype (· ∈ Tset G u)) =
        (univ.filter fun w => G.Adj (e a) w ∧ G.Adj (e b) w).subtype (· ∈ Tset G u) := by
      ext ⟨w, hw⟩; simp
    rw [hI, card_subtype, filter_filter]
    have e1 : ((univ.filter fun w => (G.Adj (e a) w ∧ G.Adj (e b) w) ∧ w ∈ Tset G u).card : ℤ) =
        crossInter G u (e a) (e b) := by
      rw [natCast_card_filter, crossInter]
      exact sum_congr rfl fun w _ => by rw [ab_eq]; simp only [ar]; split_ifs <;> simp_all
    have e2 : commonS G u (e a) (e b) = ∑ c : Fin 10, if G.Adj (e a) (e c) ∧ G.Adj (e b) (e c) then 1 else 0 := by
      rw [commonS, ← sum_label u e hinj he hsurj (fun w => ar G (e a) w * ar G (e b) w)]
      exact sum_congr rfl fun c _ => by simp only [ar]; split_ifs <;> simp_all
    rw [e1]
    show crossInter G u (e a) (e b) ≤ (if G.Adj (e a) (e b) then 3 else (fldN dP a : ℤ) + fldN dP b - 14) - 1
      - ∑ c : Fin 10, (if G.Adj (e a) (e c) ∧ G.Adj (e b) (e c) then 1 else 0)
    rw [hd a, hd b, ← e2]
    exact hx
  dRange := hdr

end LeapsInBounds.Proofs.BookRamsey4722.Gen
