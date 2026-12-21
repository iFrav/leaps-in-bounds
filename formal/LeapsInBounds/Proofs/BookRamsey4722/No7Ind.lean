module

public import LeapsInBounds.Proofs.BookRamsey4722.No7WitCore
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No7

open Finset

theorem ind_mul {n : ℕ} (s t : Finset (Fin n)) :
    ∑ x : Fin n, (if x ∈ s then (1 : ℤ) else 0) * (if x ∈ t then 1 else 0) = ((s ∩ t).card : ℤ) := by
  rw [card_eq_sum_ones, Nat.cast_sum, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ s ∩ t)]
  rw [Finset.filter_mem_eq_inter, univ_inter]
  have h0 : ∑ x ∈ univ.filter (fun x => x ∉ s ∩ t),
      (if x ∈ s then (1 : ℤ) else 0) * (if x ∈ t then 1 else 0) = 0 :=
    sum_eq_zero fun x hx => by
      rw [mem_filter, mem_inter] at hx
      by_cases a : x ∈ s <;> by_cases b : x ∈ t <;> simp_all
  rw [h0, add_zero]
  exact sum_congr rfl fun x hx => by rw [mem_inter] at hx; simp [hx.1, hx.2]

end LeapsInBounds.Proofs.BookRamsey4722.No7
