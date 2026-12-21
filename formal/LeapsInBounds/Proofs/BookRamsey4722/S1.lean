module

public import LeapsInBounds.Proofs.BookRamsey4722.Basic

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

def hS (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (u x : Fin 22) : ℤ := ∑ y, ar G x y * ar G u y

theorem ar_sq (x y : Fin 22) : ar G x y * ar G x y = ar G x y := by
  simp only [ar]; split_ifs <;> norm_num

theorem sum_ar_eq_degR (y : Fin 22) : ∑ x, ar G x y = degR G y := by
  simp only [degR]; exact sum_congr rfl fun x _ => ar_symm G x y

theorem hS_self (u : Fin 22) : hS G u u = degR G u := by
  simp only [hS, ar_sq, degR]

theorem sum_hS (u : Fin 22) : ∑ x, hS G u x = ∑ i, ar G u i * degR G i := by
  simp only [hS]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_mul, sum_ar_eq_degR, mul_comm]

theorem sum_split (u : Fin 22) (F : Fin 22 → ℤ) :
    ∑ x, F x = F u + ∑ x, ar G u x * F x + ∑ x, ab G u x * F x := by
  rw [sum_ab_row]; ring

theorem sum_red_weight (u : Fin 22) :
    ∑ i, ar G u i * ∑ j, ar G i j * ar G u j * degR G j = ∑ j, ar G u j * hS G u j * degR G j := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [hS, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [ar_symm G i j]; ring

theorem sum_cRR_S (u : Fin 22) :
    ∑ i, ar G u i * ∑ j, ar G u j * cRR G i j = ∑ x, hS G u x ^ 2 := by
  have hx : ∀ x, hS G u x ^ 2 = ∑ i, ∑ j, ar G u i * ar G u j * (ar G i x * ar G j x) := by
    intro x
    rw [sq, hS, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [ar_symm G x i, ar_symm G x j]; ring
  simp only [hx, cRR, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun j _ => by ring

theorem inner_tdef (u i : Fin 22) :
    ∑ j, ar G u j * tdef G i j =
      17 * hS G u i + degR G u * degR G i + ∑ j, ar G u j * degR G j - 14 * degR G u
        - ar G u i * (2 * degR G i - 14) - hS G u i * degR G i - ∑ j, ar G i j * ar G u j * degR G j
        - ∑ j, ar G u j * cRR G i j + ar G u i * degR G i := by
  have tp : ∀ j, tdef G i j = 3 * ar G i j + ab G i j * (degR G i + degR G j - 14)
      - (1 - (if j = i then 1 else 0)) * cRR G i j := by
    intro j
    rw [tdef_point (V := Fin Cell.N) G i j, CR_eq, CB_eq, card_eq]; ring
  have e1 : ∑ j, ar G u j * (ab G i j * (degR G i + degR G j - 14)) =
      ∑ j, ar G u j * (degR G i + degR G j - 14) - ar G u i * (2 * degR G i - 14)
        - ∑ j, ar G i j * (ar G u j * (degR G i + degR G j - 14)) := by
    have h := sum_ab_row (G := G) i (fun j => ar G u j * (degR G i + degR G j - 14))
    calc ∑ j, ar G u j * (ab G i j * (degR G i + degR G j - 14))
        = ∑ j, ab G i j * (ar G u j * (degR G i + degR G j - 14)) := sum_congr rfl fun j _ => by ring
      _ = _ := by rw [h]; ring
  have e2 : ∑ j, ar G u j * ((1 - (if j = i then 1 else 0)) * cRR G i j) =
      ∑ j, ar G u j * cRR G i j - ar G u i * degR G i := by
    have : ∀ j, ar G u j * ((1 - (if j = i then (1 : ℤ) else 0)) * cRR G i j) =
        ar G u j * cRR G i j - (if j = i then ar G u j * cRR G i j else 0) := by
      intro j; split_ifs <;> ring
    rw [sum_congr rfl fun j _ => this j, sum_sub_distrib, sum_ite_eq']
    simp [cRR_self]
  have e3 : ∑ j, ar G u j * (degR G i + degR G j - 14) =
      degR G u * degR G i + ∑ j, ar G u j * degR G j - 14 * degR G u := by
    have : ∀ j, ar G u j * (degR G i + degR G j - 14) =
        degR G i * ar G u j + ar G u j * degR G j - 14 * ar G u j := by intro j; ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    simp only [degR]; ring
  have e4 : ∑ j, ar G i j * (ar G u j * (degR G i + degR G j - 14)) =
      hS G u i * degR G i + ∑ j, ar G i j * ar G u j * degR G j - 14 * hS G u i := by
    have : ∀ j, ar G i j * (ar G u j * (degR G i + degR G j - 14)) =
        degR G i * (ar G i j * ar G u j) + ar G i j * ar G u j * degR G j - 14 * (ar G i j * ar G u j) := by
      intro j; ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, hS]; ring
  have e5 : ∑ j, ar G u j * (3 * ar G i j) = 3 * hS G u i := by
    simp only [hS, mul_sum]; refine sum_congr rfl fun j _ => ?_; ring
  calc ∑ j, ar G u j * tdef G i j
      = ∑ j, ar G u j * (3 * ar G i j) + ∑ j, ar G u j * (ab G i j * (degR G i + degR G j - 14))
        - ∑ j, ar G u j * ((1 - (if j = i then 1 else 0)) * cRR G i j) := by
          rw [← sum_add_distrib, ← sum_sub_distrib]
          refine sum_congr rfl fun j _ => ?_
          rw [tp j]; ring
    _ = _ := by rw [e5, e1, e2, e3, e4]; ring

theorem sum_tdef_S (u : Fin 22) :
    ∑ i, ar G u i * ∑ j, ar G u j * tdef G i j =
      17 * ∑ i, ar G u i * hS G u i + (2 * degR G u - 1) * ∑ i, ar G u i * degR G i
        - 2 * ∑ j, ar G u j * hS G u j * degR G j - 14 * degR G u * (degR G u - 1) - ∑ x, hS G u x ^ 2 := by
  have hss : ∀ i, ar G u i * ar G u i = ar G u i := fun i => ar_sq u i
  simp only [inner_tdef]
  have r1 := sum_red_weight (G := G) u
  have r2 := sum_cRR_S (G := G) u
  have hk' : ∑ i, ar G u i = degR G u := rfl
  have expand : ∀ i, ar G u i * (17 * hS G u i + degR G u * degR G i + ∑ j, ar G u j * degR G j - 14 * degR G u
      - ar G u i * (2 * degR G i - 14) - hS G u i * degR G i - ∑ j, ar G i j * ar G u j * degR G j
      - ∑ j, ar G u j * cRR G i j + ar G u i * degR G i) =
      17 * (ar G u i * hS G u i) + degR G u * (ar G u i * degR G i)
        + (∑ j, ar G u j * degR G j - 14 * degR G u) * ar G u i
        - (ar G u i * ar G u i) * (2 * degR G i - 14) - ar G u i * hS G u i * degR G i
        - ar G u i * ∑ j, ar G i j * ar G u j * degR G j - ar G u i * ∑ j, ar G u j * cRR G i j
        + (ar G u i * ar G u i) * degR G i := by intro i; ring
  simp only [expand, hss, sum_add_distrib, sum_sub_distrib, ← mul_sum, r1, r2, hk']
  have : ∑ i, ar G u i * (2 * degR G i - 14) = 2 * ∑ i, ar G u i * degR G i - 14 * degR G u := by
    simp only [mul_sub, sum_sub_distrib]
    rw [mul_sum, ← hk', mul_sum]
    congr 1 <;> exact sum_congr rfl fun i _ => by ring
  rw [this]
  ring

theorem S1_identity (u : Fin 22) (τ : ℤ) :
    ∑ i, ar G u i * ((3 - hS G u i) * (2 - hS G u i) + (13 - 2 * degR G i + 2 * τ) * (3 - hS G u i))
      + ∑ w, ab G u w * ((hS G u w - τ) * (hS G u w - τ - 1))
      + ∑ i, ar G u i * ∑ j, ar G u j * tdef G i j
    = 2 * (degR G u - 4 - τ) * ∑ i, ar G u i * degR G i - 15 * degR G u * (degR G u - 4)
      + 8 * τ * degR G u + (21 - degR G u) * τ * (τ + 1) := by
  set k := degR G u with hk
  set A1 := ∑ i, ar G u i * hS G u i
  set A2 := ∑ i, ar G u i * degR G i
  set A3 := ∑ j, ar G u j * hS G u j * degR G j
  set A5 := ∑ i, ar G u i * hS G u i ^ 2
  set A6 := ∑ w, ab G u w * hS G u w ^ 2
  set A7 := ∑ w, ab G u w * hS G u w
  have hD := sum_tdef_S (G := G) u

  have hsq : ∑ x, hS G u x ^ 2 = k ^ 2 + A5 + A6 := by
    rw [sum_split (G := G) u (fun x => hS G u x ^ 2), hS_self]
  have hT : A7 = A2 - k - A1 := by
    have := sum_split (G := G) u (fun x => hS G u x)
    rw [sum_hS, hS_self] at this
    linarith
  have hTc : ∑ w, ab G u w = 21 - k := by
    have := sum_ab_row (G := G) u (fun _ => (1 : ℤ))
    simp only [mul_one] at this
    have hk2 : ∑ x, ar G u x = k := by rw [hk]; rfl
    rw [this, hk2]; simp

  have hS' : ∑ i, ar G u i * ((3 - hS G u i) * (2 - hS G u i) + (13 - 2 * degR G i + 2 * τ) * (3 - hS G u i)) =
      A5 - 18 * A1 - 6 * A2 + 2 * A3 + (45 + 6 * τ) * k - 2 * τ * A1 := by
    have : ∀ i, ar G u i * ((3 - hS G u i) * (2 - hS G u i) + (13 - 2 * degR G i + 2 * τ) * (3 - hS G u i)) =
        ar G u i * hS G u i ^ 2 - 18 * (ar G u i * hS G u i) - 6 * (ar G u i * degR G i)
          + 2 * (ar G u i * hS G u i * degR G i) + (45 + 6 * τ) * ar G u i - 2 * τ * (ar G u i * hS G u i) := by
      intro i; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rfl
  have hT' : ∑ w, ab G u w * ((hS G u w - τ) * (hS G u w - τ - 1)) = A6 - (2 * τ + 1) * A7 + τ * (τ + 1) * (21 - k) := by
    have : ∀ w, ab G u w * ((hS G u w - τ) * (hS G u w - τ - 1)) =
        ab G u w * hS G u w ^ 2 - (2 * τ + 1) * (ab G u w * hS G u w) + τ * (τ + 1) * ab G u w := by
      intro w; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hTc]
    rfl
  rw [hS', hT', hD, hsq, hT]
  ring

theorem S1_le (hG : Valid G) (u : Fin 22) (τ : ℤ) :
    ∑ i, ar G u i * ((3 - hS G u i) * (2 - hS G u i) + (13 - 2 * degR G i + 2 * τ) * (3 - hS G u i))
      + ∑ w, ab G u w * ((hS G u w - τ) * (hS G u w - τ - 1))
    ≤ 2 * (degR G u - 4 - τ) * ∑ i, ar G u i * degR G i - 15 * degR G u * (degR G u - 4)
      + 8 * τ * degR G u + (21 - degR G u) * τ * (τ + 1) := by
  have h := S1_identity (G := G) u τ
  have : 0 ≤ ∑ i, ar G u i * ∑ j, ar G u j * tdef G i j := by
    refine sum_nonneg fun i _ => mul_nonneg ?_ (sum_nonneg fun j _ => mul_nonneg ?_ (tdef_nonneg' hG i j)) <;>
      simp only [ar] <;> split_ifs <;> norm_num
  linarith

theorem S1_ineq_root10 (hG : Valid G) (u : Fin 22) (hu : degR G u = 10) :
    ∑ i, ar G u i * (hS G u i * (hS G u i - 1) + (2 * degR G i - 17) * hS G u i)
      + ∑ w, ab G u w * (hS G u w * (hS G u w - 1))
    ≤ 18 * ∑ i, ar G u i * degR G i - 1350 := by
  have h := S1_le hG u 0
  have e1 : ∀ i, ar G u i * ((3 - hS G u i) * (2 - hS G u i) + (13 - 2 * degR G i + 2 * 0) * (3 - hS G u i)) =
      ar G u i * (hS G u i * (hS G u i - 1) + (2 * degR G i - 17) * hS G u i) + 45 * ar G u i
        - 6 * (ar G u i * degR G i) := by intro i; ring
  have e2 : ∀ w, ab G u w * ((hS G u w - 0) * (hS G u w - 0 - 1)) = ab G u w * (hS G u w * (hS G u w - 1)) := by
    intro w; ring
  simp only [e1, e2, sum_add_distrib, sum_sub_distrib, ← mul_sum] at h
  have hk : ∑ i, ar G u i = 10 := by rw [← hu]; rfl
  rw [hk, hu] at h
  linarith

end LeapsInBounds.Proofs.BookRamsey4722
