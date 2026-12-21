module

public import LeapsInBounds.Proofs.BookRamsey4722.S1

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722

open LeapsInBounds.Proofs.BookRamseyGen Finset

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

namespace No7

def qT (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u t : Fin 22) : ℤ := ∑ x, ab G u x * ar G x t

theorem ar01 (u w : Fin 22) : ar G u w = 0 ∨ ar G u w = 1 := by
  unfold ar; split_ifs <;> simp

theorem ab01 (u w : Fin 22) : ab G u w = 0 ∨ ab G u w = 1 := by
  unfold ab ar; split_ifs with h1 h2 <;> simp_all

theorem ab_sq (u w : Fin 22) : ab G u w * ab G u w = ab G u w := by
  rcases ab01 (G := G) u w with h | h <;> simp [h]

theorem ab_nonneg (u w : Fin 22) : 0 ≤ ab G u w := by
  rcases ab01 (G := G) u w with h | h <;> simp [h]

theorem ar_nonneg (u w : Fin 22) : 0 ≤ ar G u w := by
  rcases ar01 (G := G) u w with h | h <;> simp [h]

theorem partition (u t : Fin 22) : ab G u t + ar G u t + (if t = u then 1 else 0) = 1 := by
  unfold ab; split_ifs with h
  · subst h; simp [ar_self]
  · ring

theorem ab_ar (u x : Fin 22) : ab G u x * ar G x u = 0 := by
  unfold ab ar; split_ifs with h1 h2 h3 <;> simp_all [G.adj_comm]

theorem sum_ab (u : Fin 22) : ∑ x, ab G u x = 21 - degR G u := by
  have : ∀ x, ab G u x = (1 - if x = u then 1 else 0) - ar G u x := by intro x; unfold ab; split_ifs <;> ring
  simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
    degR]
  norm_num

theorem qT_self (u : Fin 22) : qT G u u = 0 := by
  simp [qT, ab_ar]

theorem qT_of_T (u x : Fin 22) : ab G u x * qT G u x = ab G u x * (degR G x - cRR G u x) := by
  have e : qT G u x = ∑ y, (if y = u then 0 else 1) * ar G x y - cRR G u x := by
    simp only [qT, cRR, ab, sub_mul, sum_sub_distrib]
    congr 1
    · exact sum_congr rfl fun y _ => by rw [ar_symm]
    · exact sum_congr rfl fun y _ => by rw [ar_symm G y x]
  have e2 : ∑ y, (if y = u then (0 : ℤ) else 1) * ar G x y = degR G x - ar G x u := by
    have : ∀ y, (if y = u then (0 : ℤ) else 1) * ar G x y = ar G x y - (if y = u then ar G x y else 0) := by
      intro y; split_ifs <;> ring
    simp only [this, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, degR]
  rw [e, e2]
  have := ab_ar (G := G) u x
  linear_combination -this

theorem pair_sum (u : Fin 22) :
    ∑ x, ∑ y, ab G u x * ab G u y * cRR G x y = ∑ t, qT G u t ^ 2 := by
  have e1 : ∀ x y, ab G u x * ab G u y * cRR G x y = ∑ t, (ab G u x * ar G x t) * (ab G u y * ar G y t) :=
    fun x y => by simp only [cRR, mul_sum]; exact sum_congr rfl fun t _ => by ring
  have e2 : ∀ x, ∑ y, ∑ t, (ab G u x * ar G x t) * (ab G u y * ar G y t) =
      ∑ t, ∑ y, (ab G u x * ar G x t) * (ab G u y * ar G y t) := fun x => sum_comm
  simp only [e1, e2]
  rw [sum_comm]
  exact sum_congr rfl fun t _ => by rw [sq, qT, sum_mul_sum]

theorem cap_pair (hG : Valid G) (u x y : Fin 22) (_hu : degR G u = 7) :
    ab G u x * ab G u y * cRR G x y ≤ ab G u x * ab G u y *
      (3 * ar G x y + (1 - ar G x y) * (degR G x + degR G y - 14) + (if x = y then 14 - degR G x else 0)) := by
  rcases ab01 (G := G) u x with hx | hx
  · simp [hx]
  rcases ab01 (G := G) u y with hy | hy
  · simp [hy]
  rw [hx, hy]
  by_cases hxy : x = y
  · subst hxy; simp [cRR_self, ar_self]
  · simp only [hxy, ite_false, one_mul, add_zero]
    by_cases a : G.Adj x y
    · have : ar G x y = 1 := by simp [ar, a]
      rw [this]; have := codeg_red hG hxy a; linarith
    · have : ar G x y = 0 := by simp [ar, a]
      rw [this]; have := codeg_blue hG hxy a; linarith

theorem handshake (u : Fin 22) : ∑ z, ar G u z * qT G u z = ∑ x, ab G u x * cRR G u x := by
  simp only [qT, cRR, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_
  rw [ar_symm G x z]; ring

theorem delta_ge (hG : Valid G) (u w : Fin 22) (hu : degR G u = 7) (hw : ab G u w = 1) : 7 ≤ qT G u w := by
  have e := qT_of_T (G := G) u w
  rw [hw, one_mul, one_mul] at e
  have ne : u ≠ w := by intro h; subst h; simp [ab_self] at hw
  have na : ¬ G.Adj u w := by
    intro a; have : ar G u w = 1 := by simp [ar, a]
    simp [ab, ne.symm, this] at hw
  have := codeg_blue hG ne na
  linarith

def capT (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (x y : Fin 22) : ℤ :=
  3 * ar G x y + (1 - ar G x y) * (degR G x + degR G y - 14) + (if x = y then 14 - degR G x else 0)

theorem theoremA_eq (u : Fin 22) (hu : degR G u = 7) :
    (∑ x, ∑ y, (ab G u x * ab G u y * capT G x y - ab G u x * ab G u y * cRR G x y)) +
      (∑ w, ab G u w * ((qT G u w - 7) * (qT G u w + 2 * degR G w - 23)) +
       ∑ z, ar G u z * ((qT G u z - 6) * (qT G u z - 7))) = 0 := by

  set P := ∑ x, ab G u x * qT G u x ^ 2
  set X := ∑ x, ab G u x * (degR G x * qT G u x)
  set R1 := ∑ x, ab G u x * qT G u x
  set Dd := ∑ x, ab G u x * degR G x
  set Rr := ∑ x, ab G u x * cRR G u x
  set Ss := ∑ z, ar G u z * qT G u z ^ 2
  set S1 := ∑ z, ar G u z * qT G u z
  have hab : ∑ x, ab G u x = 14 := by rw [sum_ab, hu]; norm_num
  have har : ∑ z, ar G u z = 7 := by simpa [degR] using hu

  have hsplit : ∑ t, qT G u t ^ 2 = P + Ss := by
    have : ∀ t, qT G u t ^ 2 = ab G u t * qT G u t ^ 2 + ar G u t * qT G u t ^ 2 +
        (if t = u then qT G u t ^ 2 else 0) := by
      intro t; have := partition (G := G) u t
      split_ifs at this ⊢ <;> linear_combination (-(qT G u t ^ 2)) * this
    rw [sum_congr rfl fun t _ => this t]
    simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true, qT_self, P, Ss]; ring

  have hsum : (∑ x, ∑ y, (ab G u x * ab G u y * capT G x y - ab G u x * ab G u y * cRR G x y)) =
      (∑ x, ∑ y, ab G u x * ab G u y * capT G x y) - (P + Ss) := by
    rw [← hsplit, ← pair_sum]; simp only [sum_sub_distrib]

  have q_symm : ∀ x, ∑ y, ab G u y * ar G x y = qT G u x := fun x =>
    sum_congr rfl fun y _ => by rw [ar_symm]
  have r1 : ∑ x, ∑ y, ab G u x * ab G u y * (3 * ar G x y) = 3 * R1 := by
    simp only [R1, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← q_symm x, mul_sum, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have r2 : ∑ x, ∑ y, ab G u x * ab G u y * ((1 - ar G x y) * (degR G x + degR G y - 14)) =
      2 * ∑ x, ab G u x * ((degR G x - 7) * (14 - qT G u x)) := by
    have half : ∀ x, ∑ y, ab G u x * ab G u y * ((1 - ar G x y) * (degR G x - 7)) =
        ab G u x * ((degR G x - 7) * (14 - qT G u x)) := by
      intro x
      have : ∑ y, ab G u y * (1 - ar G x y) = 14 - qT G u x := by
        simp only [mul_sub, mul_one, sum_sub_distrib, hab, q_symm]
      rw [← this, mul_sum, mul_sum]
      exact sum_congr rfl fun y _ => by ring
    have e : ∀ x y, ab G u x * ab G u y * ((1 - ar G x y) * (degR G x + degR G y - 14)) =
        ab G u x * ab G u y * ((1 - ar G x y) * (degR G x - 7)) +
        ab G u y * ab G u x * ((1 - ar G y x) * (degR G y - 7)) := by
      intro x y; rw [ar_symm G y x]; ring
    simp only [e, sum_add_distrib]
    rw [sum_comm (f := fun x y => ab G u y * ab G u x * ((1 - ar G y x) * (degR G y - 7)))]
    simp only [half]; ring
  have r3 : ∑ x, ∑ y, ab G u x * ab G u y * (if x = y then 14 - degR G x else 0) = 14 * 14 - Dd := by
    have : ∀ x, ∑ y, ab G u x * ab G u y * (if x = y then 14 - degR G x else 0) =
        ab G u x * (14 - degR G x) := by
      intro x
      have : ∀ y, ab G u x * ab G u y * (if x = y then 14 - degR G x else 0) =
          if x = y then ab G u x * ab G u x * (14 - degR G x) else 0 := by
        intro y; split_ifs with h <;> [subst h; skip] <;> ring
      simp only [this, sum_ite_eq, mem_univ, ite_true, ab_sq]
    simp only [this, mul_sub, sum_sub_distrib, ← sum_mul, hab, Dd]
  have hrhs : ∑ x, ∑ y, ab G u x * ab G u y * capT G x y =
      3 * R1 + 2 * ∑ x, ab G u x * ((degR G x - 7) * (14 - qT G u x)) + (14 * 14 - Dd) := by
    rw [← r1, ← r2, ← r3]; simp only [capT, mul_add, sum_add_distrib]
  rw [hrhs] at hsum

  have m1 : ∑ x, ab G u x * ((degR G x - 7) * (14 - qT G u x)) = 14 * Dd - X - 98 * 14 + 7 * R1 := by
    have : ∀ x, ab G u x * ((degR G x - 7) * (14 - qT G u x)) =
        14 * (ab G u x * degR G x) - ab G u x * (degR G x * qT G u x) - 98 * ab G u x + 7 * (ab G u x * qT G u x) := by
      intro x; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hab, Dd, X, R1]
  have hD : Dd = R1 + Rr := by
    simp only [Dd, R1, Rr, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by have := qT_of_T (G := G) u x; linear_combination -this
  have hH : S1 = Rr := handshake u
  have t1 : ∑ w, ab G u w * ((qT G u w - 7) * (qT G u w + 2 * degR G w - 23)) =
      P + 2 * X - 30 * R1 - 14 * Dd + 161 * 14 := by
    have : ∀ w, ab G u w * ((qT G u w - 7) * (qT G u w + 2 * degR G w - 23)) =
        ab G u w * qT G u w ^ 2 + 2 * (ab G u w * (degR G w * qT G u w)) - 30 * (ab G u w * qT G u w) -
          14 * (ab G u w * degR G w) + 161 * ab G u w := by intro w; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hab, P, X, R1, Dd]
  have t2 : ∑ z, ar G u z * ((qT G u z - 6) * (qT G u z - 7)) = Ss - 13 * S1 + 42 * 7 := by
    have : ∀ z, ar G u z * ((qT G u z - 6) * (qT G u z - 7)) =
        ar G u z * qT G u z ^ 2 - 13 * (ar G u z * qT G u z) + 42 * ar G u z := by intro z; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, har, Ss, S1]
  rw [hsum, t1, t2, m1]
  linarith

theorem theoremA_ineq (hG : Valid G) (u : Fin 22) (hu : degR G u = 7) :
    ∑ w, ab G u w * ((qT G u w - 7) * (qT G u w + 2 * degR G w - 23)) +
      ∑ z, ar G u z * ((qT G u z - 6) * (qT G u z - 7)) ≤ 0 := by
  have e := theoremA_eq (G := G) u hu
  have : 0 ≤ ∑ x, ∑ y, (ab G u x * ab G u y * capT G x y - ab G u x * ab G u y * cRR G x y) :=
    sum_nonneg fun x _ => sum_nonneg fun y _ => by have := cap_pair hG u x y hu; simp only [capT]; linarith
  linarith

theorem corollaryA1 (hG : Valid G) (hdeg : ∀ v, 7 ≤ degR G v ∧ degR G v ≤ 10) (u : Fin 22) (hu : degR G u = 7) :
    (∀ w, ab G u w = 1 → degR G w = 10 ∧ cRR G u w = 3 ∧ qT G u w = 7) ∧
    (∀ z, ar G u z = 1 → qT G u z = 6) ∧
    (∀ x y, x ≠ y → ab G u x = 1 → ab G u y = 1 →
      cRR G x y = 3 * ar G x y + (1 - ar G x y) * (degR G x + degR G y - 14)) := by
  have hA := theoremA_ineq hG u hu

  have tw : ∀ w, 0 ≤ ab G u w * ((qT G u w - 7) * (qT G u w + 2 * degR G w - 23)) := by
    intro w
    rcases ab01 (G := G) u w with h | h
    · simp [h]
    rw [h, one_mul]
    have q7 := delta_ge hG u w hu h
    have e := qT_of_T (G := G) u w; rw [h, one_mul, one_mul] at e
    have r0 : 0 ≤ cRR G u w := sum_nonneg fun i _ => mul_nonneg (ar_nonneg _ _) (ar_nonneg _ _)
    rcases eq_or_lt_of_le q7 with h7 | h7
    · rw [← h7]; simp
    · apply mul_nonneg <;> linarith [(hdeg w).1]
  have tz : ∀ z, 0 ≤ ar G u z * ((qT G u z - 6) * (qT G u z - 7)) := by
    intro z
    apply mul_nonneg (ar_nonneg _ _)
    rcases le_or_gt (qT G u z) 6 with h | h
    · nlinarith
    · have : 7 ≤ qT G u z := by omega
      nlinarith
  have s1 := sum_nonneg fun w (_ : w ∈ univ) => tw w
  have s2 := sum_nonneg fun z (_ : z ∈ univ) => tz z
  have z1 : ∑ w, ab G u w * ((qT G u w - 7) * (qT G u w + 2 * degR G w - 23)) = 0 := by linarith
  have z2 : ∑ z, ar G u z * ((qT G u z - 6) * (qT G u z - 7)) = 0 := by linarith
  rw [sum_eq_zero_iff_of_nonneg fun w _ => tw w] at z1
  rw [sum_eq_zero_iff_of_nonneg fun z _ => tz z] at z2

  have d7 : ∀ w, ab G u w = 1 → qT G u w = 7 := by
    intro w h
    have q7 := delta_ge hG u w hu h
    have e := qT_of_T (G := G) u w; rw [h, one_mul, one_mul] at e
    have r0 : 0 ≤ cRR G u w := sum_nonneg fun i _ => mul_nonneg (ar_nonneg _ _) (ar_nonneg _ _)
    have := z1 w (mem_univ _); rw [h, one_mul] at this
    rcases mul_eq_zero.1 this with h1 | h1 <;> [linarith; linarith [(hdeg w).2]]

  have s67 : ∀ z, ar G u z = 1 → 6 ≤ qT G u z := by
    intro z h
    have := z2 z (mem_univ _); rw [h, one_mul] at this
    rcases mul_eq_zero.1 this with h1 | h1 <;> linarith

  have hab : ∑ x, ab G u x = 14 := by rw [sum_ab, hu]; norm_num
  have har : ∑ z, ar G u z = 7 := by simpa [degR] using hu
  have hH := handshake (G := G) u
  have rT : ∀ x, ab G u x * cRR G u x = ab G u x * (degR G x - 7) := by
    intro x
    rcases ab01 (G := G) u x with h | h
    · simp [h]
    have e := qT_of_T (G := G) u x; rw [h, d7 x h] at e; rw [h]; linarith
  have lo : ∀ z, 0 ≤ ar G u z * (qT G u z - 6) := by
    intro z; rcases ar01 (G := G) u z with h | h
    · simp [h]
    · rw [h, one_mul]; linarith [s67 z h]
  have hi : ∀ x, 0 ≤ ab G u x * (10 - degR G x) := fun x =>
    mul_nonneg (ab_nonneg _ _) (by linarith [(hdeg x).2])
  have sum_lo : ∑ z, ar G u z * (qT G u z - 6) = ∑ z, ar G u z * qT G u z - 42 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, har]; ring
  have sum_hi : ∑ x, ab G u x * (10 - degR G x) = 42 - ∑ x, ab G u x * cRR G u x := by
    simp only [rT, mul_sub, sum_sub_distrib, ← sum_mul, hab]; ring
  have e1 := sum_nonneg fun z (_ : z ∈ univ) => lo z
  have e2 := sum_nonneg fun x (_ : x ∈ univ) => hi x
  have f1 : ∑ z, ar G u z * (qT G u z - 6) = 0 := by linarith
  have f2 : ∑ x, ab G u x * (10 - degR G x) = 0 := by linarith
  rw [sum_eq_zero_iff_of_nonneg fun z _ => lo z] at f1
  rw [sum_eq_zero_iff_of_nonneg fun x _ => hi x] at f2
  refine ⟨fun w h => ?_, fun z h => ?_, fun x y hxy hx hy => ?_⟩
  · have := f2 w (mem_univ _); rw [h, one_mul] at this
    have := rT w; rw [h, one_mul, one_mul] at this
    exact ⟨by linarith, by linarith, d7 w h⟩
  · have := f1 z (mem_univ _); rw [h, one_mul] at this; linarith
  ·
    have slack : ∀ a b, 0 ≤ ab G u a * ab G u b * capT G a b - ab G u a * ab G u b * cRR G a b :=
      fun a b => by have := cap_pair hG u a b hu; simp only [capT]; linarith
    have tot : ∑ a, ∑ b, (ab G u a * ab G u b * capT G a b - ab G u a * ab G u b * cRR G a b) = 0 := by
      have e := theoremA_eq (G := G) u hu
      have s1' : ∑ w, ab G u w * ((qT G u w - 7) * (qT G u w + 2 * degR G w - 23)) = 0 :=
        sum_eq_zero fun w _ => z1 w (mem_univ _)
      have s2' : ∑ z, ar G u z * ((qT G u z - 6) * (qT G u z - 7)) = 0 :=
        sum_eq_zero fun z _ => z2 z (mem_univ _)
      linarith
    have row := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ => slack a b).1 tot x (mem_univ _)
    have := (sum_eq_zero_iff_of_nonneg fun b _ => slack x b).1 row y (mem_univ _)
    simp only [capT, hx, hy, hxy, ↓reduceIte, one_mul, add_zero] at this
    linarith

end No7

end LeapsInBounds.Proofs.BookRamsey4722
