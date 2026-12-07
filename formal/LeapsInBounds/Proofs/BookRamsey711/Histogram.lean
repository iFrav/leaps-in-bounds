module

public import LeapsInBounds.Statements.BookRamsey
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# R(B_7, B_11) <= 37: the 272 admissible degree histograms

For a graph on 37 vertices with no red `B_7` and no blue `B_11`, put `f(d) = -3d^2 + 104d - 900`. The global
balance identity gives `∑_u f(d_u) = ∑_u row_u`, where every row deficit `row_u` is non-negative and even.
Since `f(d) ≤ 1` for every integer `d` and `f(d) ≤ -39` outside `14..20`, every degree lies in `14..20`. The
counts `k_d` of the degrees `14..20` then satisfy `∑ k_d = 37`, `∑ k_d f(d) ≥ 0` and even, and `∑ d k_d` even
(handshake). These conditions bound `k_14 ≤ 1`, `k_15 ≤ 2`, `k_16 ≤ 7`, `k_19 ≤ 4`, `k_20 ≤ 1`, and a bounded
enumeration checked by the kernel shows that the count vector is one of the 272 vectors in `hists` (the order of
`hist-7-11-37.json`).

The deficit, parity and balance lemmas are copied from `LeapsInBounds.Proofs.BookRamsey711.Regular18`, which copies
them from `LeapsInBounds.Proofs.BookRamseyGap34` (private there); that file extends Dai and Lin (arXiv:2606.07214)
and Kalfus and Lidicky (arXiv:2606.05629). The overall method for (7,11) follows upstream PR 334 (tre1d).
-/

namespace LeapsInBounds.Proofs.BookRamsey711
open Finset LeapsInBounds.BookRamsey

namespace HistAux

section Rigidity
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def a (i j : V) : ℤ := if G.Adj i j then 1 else 0
def d (i : V) := ∑ j, a G i j
def c (i j : V) := ∑ k, a G i k * a G j k

omit [DecidableEq V] in
theorem count (i j : V) :
    c G i j = (#(univ.filter (fun k => G.Adj i k ∧ G.Adj j k)) : ℤ) := by
  simp only [c, a, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro k _
  split_ifs <;> simp_all

omit [DecidableEq V] in
theorem cap {m : ℕ} (avoid : ¬ HasBook G m) {i j} (edge : G.Adj i j) :
    c G i j < m := by
  rw [count]
  by_contra! h
  obtain ⟨s, hs, hm⟩ := exists_subset_card_eq (Nat.cast_le.mp h)
  exact avoid ⟨i, j, edge, s, hm, fun k hk => (mem_filter.mp (hs hk)).2⟩

theorem blue_count {i j : V} (ne : i ≠ j) (na : ¬ G.Adj i j) :
    c Gᶜ i j = Fintype.card V - (2 : ℤ) - d G i - d G j + c G i j := by
  have point (k : V) : a Gᶜ i k * a Gᶜ j k =
      1 - (if k = i then 1 else 0) - (if k = j then 1 else 0) -
      a G i k - a G j k + a G i k * a G j k := by
    by_cases hi : k = i
    · subst k; simp [a, SimpleGraph.compl_adj, ne, ne.symm, na, G.adj_comm j i]
    by_cases hj : k = j
    · subst k; simp [a, SimpleGraph.compl_adj, ne, ne.symm, na]
    simp only [a, SimpleGraph.compl_adj]
    split_ifs <;> simp_all
  simp [c, d, point, sum_add_distrib, sum_sub_distrib]
  ring

omit [DecidableEq V] in
theorem walk_sum : ∑ i, ∑ j, c G i j = ∑ k, d G k ^ 2 := by
  unfold c
  simp_rw [sum_comm (f := fun j k => a G _ k * a G j k), ← mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  simp_rw [show ∀ i, a G i k = a G k i by intro i; simp [a, G.adj_comm i k]]
  rw [← sum_mul, pow_two, d]

def budget (t b : ℤ) (i j : V) : ℤ :=
  (if j = i then d G i else 0) + t * a G i j +
  (d G i + d G j - b) * a Gᶜ i j

theorem blue_degree (i : V) : d Gᶜ i = Fintype.card V - 1 - d G i := by
  have point (j : V) : a Gᶜ i j = 1 - (if j = i then 1 else 0) - a G i j := by
    by_cases h : j = i
    · subst j; simp [a]
    by_cases e : G.Adj i j <;> simp [a, SimpleGraph.compl_adj, h, Ne.symm h, e]
  simp [d, point, sum_sub_distrib]

theorem budget_sum (t b : ℤ) : ∑ i, ∑ j, budget G t b i j =
    ∑ i, (d G i + t * d G i + (2*d G i - b) * d Gᶜ i) := by
  have swap : (∑ i, ∑ j, d G j * a Gᶜ i j) = ∑ i, d G i * d Gᶜ i := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    congr! 2 with i
    simp [d, a, Gᶜ.adj_comm _ i]
  unfold d at swap
  unfold budget
  simp only [sub_mul, add_mul, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ,
    ite_true, swap, ← mul_sum, d, two_mul]

omit [DecidableEq V] in
theorem d_eq (i : V) : d G i = (G.degree i : ℤ) := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp [d, a, Finset.sum_boole]

end Rigidity

section Deficits
variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

def deficit (r : ℤ) (i j : V) := a G i j * (r - c G i j)

omit [LinearOrder V] in
theorem deficit_nn {r : ℕ} (avoid : ¬ HasBook G (r+1)) (i j : V) :
    0 ≤ deficit G r i j := by
  by_cases h : G.Adj i j
  · have := cap G avoid h
    simp [deficit, a, h]; omega
  · simp [deficit, a, h]

/-- The row counts each triangle through i twice, once in either orientation. -/
theorem row_parity (r : ℤ) (i : V) :
    (∑ j, deficit G r i j) % 2 = (d G i * r) % 2 := by
  let w (j k : V) := a G i j * (a G i k * a G j k)
  let half (j k : V) := if j < k then w j k else 0
  have split (j k : V) : w j k = half j k + half k j := by
    rcases lt_trichotomy j k with h | rfl | h
    · simp [half, h, h.not_gt]
    · simp [half, w, a]
    · simp [half, h, h.not_gt, w, a, G.adj_comm k j]; split_ifs <;> simp_all
  have walks : (∑ j, a G i j * c G i j) = 2 * ∑ j, ∑ k, half j k := by
    conv_lhs => simp only [c, mul_sum]
    change (∑ j, ∑ k, w j k) = _
    simp_rw [split, sum_add_distrib]
    rw [sum_comm (f := fun j k => half k j), two_mul]
  simp only [deficit, mul_sub, sum_sub_distrib, ← sum_mul, walks, d]
  omega

theorem slack_split (r b : ℤ) (i j : V) :
    budget G r (Fintype.card V - 2 - b) i j - c G i j =
      deficit G r i j + deficit Gᶜ b i j := by
  by_cases h : i = j
  · subst j
    have diag : c G i i = d G i := by unfold c d; congr 1; ext k; simp [a]
    simp [budget, deficit, a, diag]
  by_cases e : G.Adj i j
  · simp [budget, deficit, a, e, SimpleGraph.compl_adj, Ne.symm h]
  · rw [deficit, deficit, blue_count G h e]
    simp [budget, a, h, Ne.symm h, e, SimpleGraph.compl_adj]; ring

def row (r b : ℤ) (i : V) := (∑ j, deficit G r i j) + ∑ j, deficit Gᶜ b i j

theorem balance (r b : ℤ) :
    ∑ i, (row G r b i + (d G i ^ 2 -
      (d G i + r*d G i + (2*d G i - (Fintype.card V - 2 - b))*d Gᶜ i))) = 0 := by
  have split (i : V) : row G r b i =
      ∑ j, (budget G r (Fintype.card V - 2 - b) i j - c G i j) := by
    simp [row, slack_split, sum_add_distrib]
  simp_rw [split, sum_add_distrib, sum_sub_distrib, budget_sum, walk_sum]
  ring

end Deficits

/-- The degree weight of the budget for `(7,11)` on 37 vertices. -/
def F (x : ℤ) : ℤ := -3 * x ^ 2 + 104 * x - 900

theorem F_le_one (x : ℤ) : F x ≤ 1 := by
  unfold F
  rcases le_or_gt x 17 with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (show (0:ℤ) ≤ 53 - 3 * x by omega)]
  · nlinarith [mul_nonneg (show (0:ℤ) ≤ x - 18 by omega) (show (0:ℤ) ≤ 3 * x - 53 by omega)]

theorem F_low (x : ℤ) (h : F x ≥ -36) : 14 ≤ x ∧ x ≤ 20 := by
  unfold F at h
  constructor
  · by_contra! hx
    nlinarith [mul_nonneg (show (0:ℤ) ≤ 13 - x by omega) (show (0:ℤ) ≤ 20 - x by omega)]
  · by_contra! hx
    nlinarith [mul_nonneg (show (0:ℤ) ≤ x - 21 by omega) (show (0:ℤ) ≤ x - 14 by omega)]

/-- The candidate count vectors `[k14, ..., k20]` within the bounds forced by the budget. -/
def cands : List (List ℕ) :=
  (List.range 2).flatMap fun k0 => (List.range 3).flatMap fun k1 => (List.range 8).flatMap fun k2 =>
  (List.range 38).flatMap fun k4 => (List.range 5).flatMap fun k5 => (List.range 2).flatMap fun k6 =>
    [[k0, k1, k2, 37 - (k0 + k1 + k2 + k4 + k5 + k6), k4, k5, k6]]

/-- Count `37`, budget `≥ 0` and even, degree sum even. -/
def okB : List ℕ → Bool
  | [k0, k1, k2, k3, k4, k5, k6] =>
      (k0 + k1 + k2 + k3 + k4 + k5 + k6 == 37) &&
      decide (32 * k0 + 15 * k1 + 4 * k2 + 7 * k5 + 20 * k6 ≤ k3) &&
      ((k3 + 32 * k0 + 15 * k1 + 4 * k2 + 7 * k5 + 20 * k6) % 2 == 0) &&
      ((k1 + k3 + k5) % 2 == 0)
  | _ => false

end HistAux

@[expose] public section

/-- Number of vertices of red degree `d`. -/
def nDeg (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj] (d : ℕ) : ℕ :=
  #(Finset.univ.filter (fun u => G.degree u = d))

/-- The 272 admissible histograms; entry i is the count of degree 14 + i (length 7). -/
def hists : List (List ℕ) :=
  [[0, 0, 0, 0, 37, 0, 0], [0, 0, 0, 2, 35, 0, 0], [0, 0, 0, 4, 33, 0, 0], [0, 0, 0, 6, 31, 0, 0],
    [0, 0, 0, 7, 29, 1, 0], [0, 0, 0, 8, 29, 0, 0], [0, 0, 0, 9, 27, 1, 0],
    [0, 0, 0, 10, 27, 0, 0], [0, 0, 0, 11, 25, 1, 0], [0, 0, 0, 12, 25, 0, 0],
    [0, 0, 0, 13, 23, 1, 0], [0, 0, 0, 14, 21, 2, 0], [0, 0, 0, 14, 23, 0, 0],
    [0, 0, 0, 15, 21, 1, 0], [0, 0, 0, 16, 19, 2, 0], [0, 0, 0, 16, 21, 0, 0],
    [0, 0, 0, 17, 19, 1, 0], [0, 0, 0, 18, 17, 2, 0], [0, 0, 0, 18, 19, 0, 0],
    [0, 0, 0, 19, 17, 1, 0], [0, 0, 0, 20, 15, 2, 0], [0, 0, 0, 20, 16, 0, 1],
    [0, 0, 0, 20, 17, 0, 0], [0, 0, 0, 21, 13, 3, 0], [0, 0, 0, 21, 15, 1, 0],
    [0, 0, 0, 22, 13, 2, 0], [0, 0, 0, 22, 14, 0, 1], [0, 0, 0, 22, 15, 0, 0],
    [0, 0, 0, 23, 11, 3, 0], [0, 0, 0, 23, 13, 1, 0], [0, 0, 0, 24, 11, 2, 0],
    [0, 0, 0, 24, 12, 0, 1], [0, 0, 0, 24, 13, 0, 0], [0, 0, 0, 25, 9, 3, 0],
    [0, 0, 0, 25, 11, 1, 0], [0, 0, 0, 26, 9, 2, 0], [0, 0, 0, 26, 10, 0, 1],
    [0, 0, 0, 26, 11, 0, 0], [0, 0, 0, 27, 7, 3, 0], [0, 0, 0, 27, 8, 1, 1],
    [0, 0, 0, 27, 9, 1, 0], [0, 0, 0, 28, 5, 4, 0], [0, 0, 0, 28, 7, 2, 0],
    [0, 0, 0, 28, 8, 0, 1], [0, 0, 0, 28, 9, 0, 0], [0, 0, 0, 29, 5, 3, 0],
    [0, 0, 0, 29, 6, 1, 1], [0, 0, 0, 29, 7, 1, 0], [0, 0, 0, 30, 3, 4, 0],
    [0, 0, 0, 30, 5, 2, 0], [0, 0, 0, 30, 6, 0, 1], [0, 0, 0, 30, 7, 0, 0],
    [0, 0, 0, 31, 3, 3, 0], [0, 0, 0, 31, 4, 1, 1], [0, 0, 0, 31, 5, 1, 0],
    [0, 0, 0, 32, 1, 4, 0], [0, 0, 0, 32, 3, 2, 0], [0, 0, 0, 32, 4, 0, 1],
    [0, 0, 0, 32, 5, 0, 0], [0, 0, 0, 33, 1, 3, 0], [0, 0, 0, 33, 2, 1, 1],
    [0, 0, 0, 33, 3, 1, 0], [0, 0, 0, 34, 0, 2, 1], [0, 0, 0, 34, 1, 2, 0],
    [0, 0, 0, 34, 2, 0, 1], [0, 0, 0, 34, 3, 0, 0], [0, 0, 0, 35, 0, 1, 1],
    [0, 0, 0, 35, 1, 1, 0], [0, 0, 0, 36, 0, 0, 1], [0, 0, 0, 36, 1, 0, 0],
    [0, 0, 1, 4, 32, 0, 0], [0, 0, 1, 6, 30, 0, 0], [0, 0, 1, 8, 28, 0, 0],
    [0, 0, 1, 10, 26, 0, 0], [0, 0, 1, 11, 24, 1, 0], [0, 0, 1, 12, 24, 0, 0],
    [0, 0, 1, 13, 22, 1, 0], [0, 0, 1, 14, 22, 0, 0], [0, 0, 1, 15, 20, 1, 0],
    [0, 0, 1, 16, 20, 0, 0], [0, 0, 1, 17, 18, 1, 0], [0, 0, 1, 18, 16, 2, 0],
    [0, 0, 1, 18, 18, 0, 0], [0, 0, 1, 19, 16, 1, 0], [0, 0, 1, 20, 14, 2, 0],
    [0, 0, 1, 20, 16, 0, 0], [0, 0, 1, 21, 14, 1, 0], [0, 0, 1, 22, 12, 2, 0],
    [0, 0, 1, 22, 14, 0, 0], [0, 0, 1, 23, 12, 1, 0], [0, 0, 1, 24, 10, 2, 0],
    [0, 0, 1, 24, 11, 0, 1], [0, 0, 1, 24, 12, 0, 0], [0, 0, 1, 25, 8, 3, 0],
    [0, 0, 1, 25, 10, 1, 0], [0, 0, 1, 26, 8, 2, 0], [0, 0, 1, 26, 9, 0, 1],
    [0, 0, 1, 26, 10, 0, 0], [0, 0, 1, 27, 6, 3, 0], [0, 0, 1, 27, 8, 1, 0],
    [0, 0, 1, 28, 6, 2, 0], [0, 0, 1, 28, 7, 0, 1], [0, 0, 1, 28, 8, 0, 0],
    [0, 0, 1, 29, 4, 3, 0], [0, 0, 1, 29, 6, 1, 0], [0, 0, 1, 30, 4, 2, 0],
    [0, 0, 1, 30, 5, 0, 1], [0, 0, 1, 30, 6, 0, 0], [0, 0, 1, 31, 2, 3, 0],
    [0, 0, 1, 31, 3, 1, 1], [0, 0, 1, 31, 4, 1, 0], [0, 0, 1, 32, 0, 4, 0],
    [0, 0, 1, 32, 2, 2, 0], [0, 0, 1, 32, 3, 0, 1], [0, 0, 1, 32, 4, 0, 0],
    [0, 0, 1, 33, 0, 3, 0], [0, 0, 1, 33, 1, 1, 1], [0, 0, 1, 33, 2, 1, 0],
    [0, 0, 1, 34, 0, 2, 0], [0, 0, 1, 34, 1, 0, 1], [0, 0, 1, 34, 2, 0, 0],
    [0, 0, 1, 35, 0, 1, 0], [0, 0, 1, 36, 0, 0, 0], [0, 0, 2, 8, 27, 0, 0],
    [0, 0, 2, 10, 25, 0, 0], [0, 0, 2, 12, 23, 0, 0], [0, 0, 2, 14, 21, 0, 0],
    [0, 0, 2, 15, 19, 1, 0], [0, 0, 2, 16, 19, 0, 0], [0, 0, 2, 17, 17, 1, 0],
    [0, 0, 2, 18, 17, 0, 0], [0, 0, 2, 19, 15, 1, 0], [0, 0, 2, 20, 15, 0, 0],
    [0, 0, 2, 21, 13, 1, 0], [0, 0, 2, 22, 11, 2, 0], [0, 0, 2, 22, 13, 0, 0],
    [0, 0, 2, 23, 11, 1, 0], [0, 0, 2, 24, 9, 2, 0], [0, 0, 2, 24, 11, 0, 0],
    [0, 0, 2, 25, 9, 1, 0], [0, 0, 2, 26, 7, 2, 0], [0, 0, 2, 26, 9, 0, 0],
    [0, 0, 2, 27, 7, 1, 0], [0, 0, 2, 28, 5, 2, 0], [0, 0, 2, 28, 6, 0, 1],
    [0, 0, 2, 28, 7, 0, 0], [0, 0, 2, 29, 3, 3, 0], [0, 0, 2, 29, 5, 1, 0],
    [0, 0, 2, 30, 3, 2, 0], [0, 0, 2, 30, 4, 0, 1], [0, 0, 2, 30, 5, 0, 0],
    [0, 0, 2, 31, 1, 3, 0], [0, 0, 2, 31, 3, 1, 0], [0, 0, 2, 32, 1, 2, 0],
    [0, 0, 2, 32, 2, 0, 1], [0, 0, 2, 32, 3, 0, 0], [0, 0, 2, 33, 1, 1, 0],
    [0, 0, 2, 34, 0, 0, 1], [0, 0, 2, 34, 1, 0, 0], [0, 0, 3, 12, 22, 0, 0],
    [0, 0, 3, 14, 20, 0, 0], [0, 0, 3, 16, 18, 0, 0], [0, 0, 3, 18, 16, 0, 0],
    [0, 0, 3, 19, 14, 1, 0], [0, 0, 3, 20, 14, 0, 0], [0, 0, 3, 21, 12, 1, 0],
    [0, 0, 3, 22, 12, 0, 0], [0, 0, 3, 23, 10, 1, 0], [0, 0, 3, 24, 10, 0, 0],
    [0, 0, 3, 25, 8, 1, 0], [0, 0, 3, 26, 6, 2, 0], [0, 0, 3, 26, 8, 0, 0],
    [0, 0, 3, 27, 6, 1, 0], [0, 0, 3, 28, 4, 2, 0], [0, 0, 3, 28, 6, 0, 0],
    [0, 0, 3, 29, 4, 1, 0], [0, 0, 3, 30, 2, 2, 0], [0, 0, 3, 30, 4, 0, 0],
    [0, 0, 3, 31, 2, 1, 0], [0, 0, 3, 32, 0, 2, 0], [0, 0, 3, 32, 1, 0, 1],
    [0, 0, 3, 32, 2, 0, 0], [0, 0, 3, 33, 0, 1, 0], [0, 0, 3, 34, 0, 0, 0],
    [0, 0, 4, 16, 17, 0, 0], [0, 0, 4, 18, 15, 0, 0], [0, 0, 4, 20, 13, 0, 0],
    [0, 0, 4, 22, 11, 0, 0], [0, 0, 4, 23, 9, 1, 0], [0, 0, 4, 24, 9, 0, 0],
    [0, 0, 4, 25, 7, 1, 0], [0, 0, 4, 26, 7, 0, 0], [0, 0, 4, 27, 5, 1, 0],
    [0, 0, 4, 28, 5, 0, 0], [0, 0, 4, 29, 3, 1, 0], [0, 0, 4, 30, 1, 2, 0],
    [0, 0, 4, 30, 3, 0, 0], [0, 0, 4, 31, 1, 1, 0], [0, 0, 4, 32, 1, 0, 0],
    [0, 0, 5, 20, 12, 0, 0], [0, 0, 5, 22, 10, 0, 0], [0, 0, 5, 24, 8, 0, 0],
    [0, 0, 5, 26, 6, 0, 0], [0, 0, 5, 27, 4, 1, 0], [0, 0, 5, 28, 4, 0, 0],
    [0, 0, 5, 29, 2, 1, 0], [0, 0, 5, 30, 2, 0, 0], [0, 0, 5, 31, 0, 1, 0],
    [0, 0, 5, 32, 0, 0, 0], [0, 0, 6, 24, 7, 0, 0], [0, 0, 6, 26, 5, 0, 0],
    [0, 0, 6, 28, 3, 0, 0], [0, 0, 6, 30, 1, 0, 0], [0, 0, 7, 28, 2, 0, 0],
    [0, 0, 7, 30, 0, 0, 0], [0, 1, 0, 15, 21, 0, 0], [0, 1, 0, 17, 19, 0, 0],
    [0, 1, 0, 19, 17, 0, 0], [0, 1, 0, 21, 15, 0, 0], [0, 1, 0, 22, 13, 1, 0],
    [0, 1, 0, 23, 13, 0, 0], [0, 1, 0, 24, 11, 1, 0], [0, 1, 0, 25, 11, 0, 0],
    [0, 1, 0, 26, 9, 1, 0], [0, 1, 0, 27, 9, 0, 0], [0, 1, 0, 28, 7, 1, 0],
    [0, 1, 0, 29, 5, 2, 0], [0, 1, 0, 29, 7, 0, 0], [0, 1, 0, 30, 5, 1, 0],
    [0, 1, 0, 31, 3, 2, 0], [0, 1, 0, 31, 5, 0, 0], [0, 1, 0, 32, 3, 1, 0],
    [0, 1, 0, 33, 1, 2, 0], [0, 1, 0, 33, 3, 0, 0], [0, 1, 0, 34, 1, 1, 0],
    [0, 1, 0, 35, 0, 0, 1], [0, 1, 0, 35, 1, 0, 0], [0, 1, 1, 19, 16, 0, 0],
    [0, 1, 1, 21, 14, 0, 0], [0, 1, 1, 23, 12, 0, 0], [0, 1, 1, 25, 10, 0, 0],
    [0, 1, 1, 26, 8, 1, 0], [0, 1, 1, 27, 8, 0, 0], [0, 1, 1, 28, 6, 1, 0],
    [0, 1, 1, 29, 6, 0, 0], [0, 1, 1, 30, 4, 1, 0], [0, 1, 1, 31, 4, 0, 0],
    [0, 1, 1, 32, 2, 1, 0], [0, 1, 1, 33, 0, 2, 0], [0, 1, 1, 33, 2, 0, 0],
    [0, 1, 1, 34, 0, 1, 0], [0, 1, 1, 35, 0, 0, 0], [0, 1, 2, 23, 11, 0, 0],
    [0, 1, 2, 25, 9, 0, 0], [0, 1, 2, 27, 7, 0, 0], [0, 1, 2, 29, 5, 0, 0],
    [0, 1, 2, 30, 3, 1, 0], [0, 1, 2, 31, 3, 0, 0], [0, 1, 2, 32, 1, 1, 0],
    [0, 1, 2, 33, 1, 0, 0], [0, 1, 3, 27, 6, 0, 0], [0, 1, 3, 29, 4, 0, 0],
    [0, 1, 3, 31, 2, 0, 0], [0, 1, 3, 33, 0, 0, 0], [0, 1, 4, 31, 1, 0, 0],
    [0, 2, 0, 30, 5, 0, 0], [0, 2, 0, 32, 3, 0, 0], [0, 2, 0, 34, 1, 0, 0],
    [0, 2, 1, 34, 0, 0, 0], [1, 0, 0, 32, 4, 0, 0], [1, 0, 0, 34, 2, 0, 0],
    [1, 0, 0, 36, 0, 0, 0]]

open HistAux in
private theorem cands_ok_sub : ∀ x ∈ cands.filter okB, x ∈ hists := by decide +kernel

open HistAux in
theorem hist_mem (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj]
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G 7) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ 11) :
    (∀ u, 14 ≤ G.degree u ∧ G.degree u ≤ 20) ∧ (List.range 7).map (fun i => nDeg G (14 + i)) ∈ hists := by
  -- budget: the sum of the row deficits is the sum of `F` over the degrees
  have hrow : ∑ i, row G 6 10 i = ∑ i, F (G.degree i) := by
    have e : ∑ i, (row G 6 10 i - F (G.degree i)) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (balance G 6 10)
      rw [blue_degree, d_eq]
      simp only [Fintype.card_fin, F]
      push_cast
      ring
    rw [Finset.sum_sub_distrib] at e
    linarith
  have nn : ∀ i, 0 ≤ row G 6 10 i := fun i =>
    add_nonneg (sum_nonneg fun j _ => deficit_nn G (r := 6) red i j)
      (sum_nonneg fun j _ => deficit_nn Gᶜ (r := 10) blue i j)
  have ev : ∀ i, row G 6 10 i % 2 = 0 := by
    intro i
    have h1 := row_parity G 6 i
    have h2 := row_parity Gᶜ 10 i
    unfold row
    omega
  have Snn : 0 ≤ ∑ i, F (G.degree i) := by
    rw [← hrow]; exact sum_nonneg fun i _ => nn i
  have Sev : (∑ i, F (G.degree i)) % 2 = 0 := by
    rw [← hrow, Finset.sum_int_mod]; simp [ev]
  -- every degree lies in 14..20
  have deg : ∀ u, 14 ≤ G.degree u ∧ G.degree u ≤ 20 := by
    intro u
    have hs := Finset.add_sum_erase univ (fun i => F (G.degree i)) (mem_univ u)
    have hle : ∑ i ∈ univ.erase u, F (G.degree i) ≤ 36 := by
      calc ∑ i ∈ univ.erase u, F (G.degree i) ≤ ∑ i ∈ univ.erase u, (1 : ℤ) :=
            sum_le_sum fun i _ => F_le_one _
        _ = 36 := by simp [Finset.card_erase_of_mem]
    have := F_low (G.degree u) (by linarith)
    omega
  refine ⟨deg, ?_⟩
  -- sums over vertices as sums over the degrees 14..20
  have maps : ∀ u ∈ (univ : Finset (Fin 37)), G.degree u ∈ Finset.Icc 14 20 :=
    fun u _ => Finset.mem_Icc.2 (deg u)
  have hcard : ∑ j ∈ Finset.Icc 14 20, nDeg G j = 37 := by
    have := Finset.card_eq_sum_card_fiberwise maps
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hF : ∑ i, F (G.degree i) = ∑ j ∈ Finset.Icc 14 20, (nDeg G j : ℤ) * F j := by
    rw [← Finset.sum_fiberwise_of_maps_to maps (f := fun i => F (G.degree i))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_congr rfl (fun i hi => show F (G.degree i) = F j by
      rw [(Finset.mem_filter.1 hi).2]), Finset.sum_const, nsmul_eq_mul]
    rfl
  have hD : ∑ i, G.degree i = ∑ j ∈ Finset.Icc 14 20, nDeg G j * j := by
    rw [← Finset.sum_fiberwise_of_maps_to maps (f := fun i => G.degree i)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_congr rfl (fun i hi => show G.degree i = j from (Finset.mem_filter.1 hi).2),
      Finset.sum_const, smul_eq_mul]
    rfl
  have hhs := G.sum_degrees_eq_twice_card_edges
  have ic : Finset.Icc 14 20 = ({14, 15, 16, 17, 18, 19, 20} : Finset ℕ) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [ic] at hcard hF hD
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    not_false_eq_true, or_self, Nat.reduceEqDiff] at hcard hF hD
  have hF' : ∑ i, F (G.degree i) = -32 * (nDeg G 14 : ℤ) - 15 * nDeg G 15 - 4 * nDeg G 16 +
      nDeg G 17 - 7 * nDeg G 19 - 20 * nDeg G 20 := by
    rw [hF]; norm_num [F]; ring
  clear hF
  have hl : (List.range 7).map (fun i => nDeg G (14 + i)) =
      [nDeg G 14, nDeg G 15, nDeg G 16, nDeg G 17, nDeg G 18, nDeg G 19, nDeg G 20] := rfl
  rw [hl]
  apply cands_ok_sub
  rw [List.mem_filter]
  constructor
  · simp only [cands, List.mem_flatMap, List.mem_range, List.mem_singleton]
    refine ⟨nDeg G 14, by omega, nDeg G 15, by omega, nDeg G 16, by omega, nDeg G 18, by omega,
      nDeg G 19, by omega, nDeg G 20, by omega, ?_⟩
    simp only [List.cons.injEq, and_true, true_and]
    omega
  · simp only [okB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> omega

end

end LeapsInBounds.Proofs.BookRamsey711
