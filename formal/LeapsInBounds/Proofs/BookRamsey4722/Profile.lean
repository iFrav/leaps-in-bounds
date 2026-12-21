module

public import LeapsInBounds.Proofs.BookRamsey4722.ProfileEnum
public import LeapsInBounds.Proofs.BookRamsey4722.Bridge

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Gen

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

def rootTyp (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u x : Fin 22) : ℕ := 4 * (G.degree x - 8) + (hS G u x).toNat

def profN (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u : Fin 22) (t : ℕ) : ℕ :=
  (univ.filter fun x => G.Adj u x ∧ rootTyp G u x = t).card

theorem ar_mul_self (u x : Fin 22) : ar G u x * ar G u x = ar G u x := by
  simp only [ar]; split_ifs <;> simp

theorem hS_nonneg (u x : Fin 22) : 0 ≤ hS G u x :=
  sum_nonneg fun y _ => by simp only [ar]; split_ifs <;> simp

theorem hS_le (hG : Valid G) (u x : Fin 22) (hx : G.Adj u x) : hS G u x ≤ 3 :=
  codeg_red hG (G.ne_of_adj hx).symm hx.symm

theorem typ_spec (hG : Valid G) (hdeg : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) (u x : Fin 22) (hx : G.Adj u x) :
    rootTyp G u x < 12 ∧ (dT (rootTyp G u x) : ℤ) = degR G x ∧ (hT (rootTyp G u x) : ℤ) = hS G u x := by
  have h0 := hS_nonneg (G := G) u x
  have h3 := hS_le hG u x hx
  have hd := hdeg x
  have hdx := degree_card G x
  obtain ⟨k, hk⟩ : ∃ k : ℕ, hS G u x = k := ⟨(hS G u x).toNat, (Int.toNat_of_nonneg h0).symm⟩
  rw [hk] at h3 ⊢
  simp only [rootTyp, hk, Int.toNat_natCast, dT, hT, hdx]
  have : k ≤ 3 := by exact_mod_cast h3
  refine ⟨by omega, ?_, ?_⟩
  · have : (4 * (G.degree x - 8) + k) / 4 = G.degree x - 8 := by omega
    rw [this]; push_cast [show 8 ≤ G.degree x from hd.1]; ring
  · have : (4 * (G.degree x - 8) + k) % 4 = k := by omega
    rw [this]

theorem sum_profN (hG : Valid G) (hdeg : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) (u : Fin 22) (f : ℕ → ℕ) :
    ∑ t ∈ range 12, profN G u t * f t = ∑ x ∈ univ.filter (G.Adj u ·), f (rootTyp G u x) := by
  rw [← sum_fiberwise_of_maps_to (g := rootTyp G u) (t := range 12)
    (fun x hx => mem_range.2 (typ_spec hG hdeg u x (mem_filter.1 hx).2).1)]
  refine sum_congr rfl fun t _ => ?_
  rw [profN, filter_filter, card_eq_sum_ones, sum_mul, one_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2.2]

theorem sum_S_int (u : Fin 22) (g : Fin 22 → ℤ) :
    ∑ x ∈ univ.filter (G.Adj u ·), g x = ∑ x, ar G u x * g x := by
  rw [sum_filter]; exact sum_congr rfl fun x _ => by simp only [ar]; split_ifs <;> simp

theorem sum_T_t (u : Fin 22) :
    ∑ w, ab G u w * hS G u w = ∑ x, ar G u x * (degR G x - 1 - hS G u x) := by
  have e : ∀ x, ar G u x * (degR G x - 1 - hS G u x) = ar G u x * ∑ w, ab G u w * ar G x w := by
    intro x
    by_cases hx : G.Adj u x
    · have hs := sum_split (G := G) u (fun w => ar G x w)
      have hxu : ar G x u = 1 := by simp [ar, G.adj_comm, hx]
      have : hS G u x = ∑ w, ar G u w * ar G x w := sum_congr rfl fun w _ => by ring
      have hux : ar G u x = 1 := by simp [ar, hx]
      rw [degR, this, hux]; linarith
    · simp [ar, hx]
  rw [sum_congr rfl fun x _ => e x]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [hS, mul_sum]
  exact sum_congr rfl fun x _ => by rw [ar_symm G x w]; ring

theorem sum_T_convex (u : Fin 22) (q : ℤ) :
    2 * q * ∑ w, ab G u w * hS G u w - q * (q + 1) * ∑ w, ab G u w ≤ ∑ w, ab G u w * (hS G u w * (hS G u w - 1)) := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun w _ => ?_
  rw [ab_eq]
  split_ifs
  · have : 0 ≤ (hS G u w - q) * (hS G u w - q - 1) := by
      rcases le_or_gt (hS G u w) q with h | h
      · nlinarith
      · have : q + 1 ≤ hS G u w := h
        nlinarith
    nlinarith
  · simp

theorem sum_ab_eq (u : Fin 22) (hu : degR G u = 10) : ∑ w, ab G u w = 11 := by
  have h1 : ((Tset G u).card : ℤ) = ∑ w, ab G u w := by
    unfold Tset; rw [natCast_card_filter]
    exact sum_congr rfl fun w _ => by rw [ab_eq]; simp [Tset]
  rw [← h1, card_Tset u hu]; rfl

theorem even_double_sum (g : Fin 22 → Fin 22 → ℤ) (hs : ∀ x y, g x y = g y x) (hd : ∀ x, g x x = 0) :
    Even (∑ x, ∑ y, g x y) := by
  have e : ∀ x y, g x y = (if x < y then g x y else 0) + (if y < x then g x y else 0) := by
    intro x y
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h, not_lt.2 h.le]
    · simp [hd]
    · simp [h, not_lt.2 h.le]
  have e2 : ∑ x, ∑ y, (if y < x then g x y else 0) = ∑ x, ∑ y, (if x < y then g x y else 0) := by
    rw [sum_comm]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hs]
  rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => e x y]
  simp only [sum_add_distrib]
  rw [e2]
  exact ⟨_, rfl⟩

theorem cast_S (hG : Valid G) (hdeg : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) (u : Fin 22) (f : ℕ → ℕ)
    (g : Fin 22 → ℤ) (hfg : ∀ x, G.Adj u x → (f (rootTyp G u x) : ℤ) = g x) :
    ((∑ t ∈ range 12, profN G u t * f t : ℕ) : ℤ) = ∑ x, ar G u x * g x := by
  rw [sum_profN hG hdeg, Nat.cast_sum, ← sum_S_int]
  exact sum_congr rfl fun x hx => hfg x (mem_filter.1 hx).2

theorem profN_card (hG : Valid G) (hdeg : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) (u : Fin 22)
    (hu : degR G u = 10) : ∑ t ∈ range 12, profN G u t = 10 := by
  have := cast_S hG hdeg u (fun _ => 1) (fun _ => 1) (fun _ _ => by simp)
  simp only [mul_one] at this
  have h2 : ∑ x, ar G u x = 10 := hu
  rw [h2] at this
  exact_mod_cast this

theorem profN_E (hG : Valid G) (hdeg : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) (u : Fin 22) :
    ((∑ t ∈ range 12, profN G u t * eT t : ℕ) : ℤ) = ∑ x, ar G u x *
      (hS G u x * (hS G u x - 1) + (2 * degR G x - 17) * hS G u x - 18 * degR G x + 200) := by
  refine cast_S hG hdeg u eT _ fun x hx => ?_
  have ⟨h12, hd, hh⟩ := typ_spec hG hdeg u x hx
  rw [eT_eq _ h12, hd, hh]

theorem profN_X (hG : Valid G) (hdeg : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) (u : Fin 22) :
    ((∑ t ∈ range 12, profN G u t * cT t : ℕ) : ℤ) = ∑ x, ar G u x * (degR G x - 1 - hS G u x) := by
  refine cast_S hG hdeg u cT _ fun x hx => ?_
  have ⟨h12, hd, hh⟩ := typ_spec hG hdeg u x hx
  have h3 := hS_le hG u x hx
  have hdx := hdeg x
  have hle : (1 : ℤ) + hT (rootTyp G u x) ≤ dT (rootTyp G u x) := by
    rw [hd, hh, degree_card]; have : (8 : ℤ) ≤ G.degree x := by exact_mod_cast hdx.1
    linarith
  have hle' : 1 + hT (rootTyp G u x) ≤ dT (rootTyp G u x) := by exact_mod_cast hle
  rw [cT, Nat.cast_sub (by omega), Nat.cast_sub (by omega), hd, hh]; push_cast; ring

theorem profN_H (hG : Valid G) (hdeg : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) (u : Fin 22) :
    ((∑ t ∈ range 12, profN G u t * hT t : ℕ) : ℤ) = ∑ x, ar G u x * hS G u x :=
  cast_S hG hdeg u hT _ fun x hx => (typ_spec hG hdeg u x hx).2.2

theorem profN_parity (hG : Valid G) (hdeg : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) (u : Fin 22) :
    (∑ t ∈ range 12, profN G u t * hT t) % 2 = 0 := by
  have hev : Even ((∑ t ∈ range 12, profN G u t * hT t : ℕ) : ℤ) := by
    rw [profN_H hG hdeg u]
    have : ∑ x, ar G u x * hS G u x = ∑ x, ∑ y, ar G u x * ar G x y * ar G u y := by
      refine sum_congr rfl fun x _ => ?_
      rw [hS, mul_sum]; exact sum_congr rfl fun y _ => by ring
    rw [this]
    exact even_double_sum _ (fun x y => by rw [ar_symm G x y]; ring) (fun x => by rw [ar_self]; ring)
  exact Nat.even_iff.1 (by exact_mod_cast hev)

theorem profN_ineq (hG : Valid G) (hdeg : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) (u : Fin 22)
    (hu : degR G u = 10) (E X : ℕ) (hE : E = ∑ t ∈ range 12, profN G u t * eT t)
    (hX : X = ∑ t ∈ range 12, profN G u t * cT t) :
    (E : ℤ) + 2 * ((X / 11 : ℕ) : ℤ) * X ≤ 650 + 11 * ((X / 11 : ℕ) : ℤ) * ((X / 11 : ℕ) + 1) := by
  have hE' := profN_E hG hdeg u; rw [← hE] at hE'
  have hX' := profN_X hG hdeg u; rw [← hX, ← sum_T_t] at hX'
  have hS1 := S1_ineq_root10 hG u hu
  have hconv := sum_T_convex (G := G) u ((X / 11 : ℕ) : ℤ)
  rw [sum_ab_eq u hu, ← hX'] at hconv
  have hsum10 : ∑ x, ar G u x = 10 := hu
  have hEexp : (E : ℤ) = ∑ i, ar G u i * (hS G u i * (hS G u i - 1) + (2 * degR G i - 17) * hS G u i)
      - 18 * ∑ i, ar G u i * degR G i + 200 * ∑ x, ar G u x := by
    rw [hE', mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [hsum10] at hEexp
  linarith

theorem profN_cond (hG : Valid G) (hdeg : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) (u : Fin 22)
    (hu : degR G u = 10) :
    profCond (∑ t ∈ range 12, profN G u t * eT t) (∑ t ∈ range 12, profN G u t * cT t)
      (∑ t ∈ range 12, profN G u t * hT t) = true := by
  have hp := profN_parity hG hdeg u
  have key := profN_ineq hG hdeg u hu _ _ rfl rfl
  generalize (∑ t ∈ range 12, profN G u t * eT t) = E at key ⊢
  generalize (∑ t ∈ range 12, profN G u t * cT t) = X at key ⊢
  generalize (∑ t ∈ range 12, profN G u t * hT t) = HS at hp ⊢
  unfold profCond
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq]
  generalize X / 11 = q at key ⊢
  have key' : E + 2 * q * X ≤ 650 + 11 * q * (q + 1) := by exact_mod_cast key
  exact ⟨hp, key'⟩

theorem profile_in_list (L : List ℕ) (P : List (ℕ × ℕ × ℕ)) (hP : ∀ a b c, a + b + c ≤ 10 → (a, b, c) ∈ P)
    (hall : P.all (chunkOk L) = true) (hG : Valid G) (hdeg : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10)
    (u : Fin 22) (hu : degR G u = 10) : keyOf (profN G u) ∈ L :=
  enum_cover3 L P hP hall _ (profN_card hG hdeg u hu) (profN_cond hG hdeg u hu)

end LeapsInBounds.Proofs.BookRamsey4722.Gen
