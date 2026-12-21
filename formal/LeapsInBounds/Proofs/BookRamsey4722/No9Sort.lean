module

public import LeapsInBounds.Proofs.BookRamsey4722.No9H
public import LeapsInBounds.Proofs.BookRamsey4722.No9GenSound
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9

open Finset No9G

theorem sum_nine (v : Fin 9 → ℕ) : ∑ i, v i = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]
  rfl

theorem sorted_q (v : Fin 9 → ℕ) (hv : Antitone v) (hs : ∑ i, v i = 3) :
    (∀ i, v i = ty Q3 i) ∨ (∀ i, v i = ty Q21 i) ∨ (∀ i, v i = ty Q111 i) := by
  rw [sum_nine] at hs
  have a : ∀ i j : Fin 9, i ≤ j → v j ≤ v i := fun i j h => hv h
  have h01 := a 0 1 (by decide); have h12 := a 1 2 (by decide); have h23 := a 2 3 (by decide)
  have h34 := a 3 4 (by decide); have h45 := a 4 5 (by decide); have h56 := a 5 6 (by decide)
  have h67 := a 6 7 (by decide); have h78 := a 7 8 (by decide)
  have z : v 3 = 0 := by omega
  have z4 : v 4 = 0 := by omega
  have z5 : v 5 = 0 := by omega
  have z6 : v 6 = 0 := by omega
  have z7 : v 7 = 0 := by omega
  have z8 : v 8 = 0 := by omega
  have c : (v 0 = 3 ∧ v 1 = 0 ∧ v 2 = 0) ∨ (v 0 = 2 ∧ v 1 = 1 ∧ v 2 = 0) ∨ (v 0 = 1 ∧ v 1 = 1 ∧ v 2 = 1) := by
    omega
  rcases c with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
  · left; intro i; fin_cases i <;> simp_all [ty, Q3]
  · right; left; intro i; fin_cases i <;> simp_all [ty, Q21]
  · right; right; intro i; fin_cases i <;> simp_all [ty, Q111]

namespace Wit9

variable (W : Wit9)
include W

theorem q_le (i : Fin 9) : W.q i ≤ 3 := by have := W.hAcard i; omega

theorem exists_sorted : ∃ σ : Equiv.Perm (Fin 9), ∃ qL ∈ [Q3, Q21, Q111], ∀ i, W.q (σ i) = ty qL i := by
  refine ⟨Tuple.sortDesc W.q, ?_⟩
  have hv : Antitone (W.q ∘ Tuple.sortDesc W.q) := Tuple.antitone_sortDesc W.q
  have hs : ∑ i, (W.q ∘ Tuple.sortDesc W.q) i = 3 := by
    rw [show ∑ i, (W.q ∘ Tuple.sortDesc W.q) i = ∑ i, W.q (Tuple.sortDesc W.q i) from rfl,
      Equiv.sum_comp (Tuple.sortDesc W.q) W.q]
    exact W.hq
  rcases sorted_q _ hv hs with h | h | h
  · exact ⟨Q3, by simp, h⟩
  · exact ⟨Q21, by simp, h⟩
  · exact ⟨Q111, by simp, h⟩

theorem degree_H (i : Fin 9) : W.H.degree i = (W.A i).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext j
  rw [SimpleGraph.mem_neighborFinset]
  rfl

theorem exists_leaf : ∃ W' : Wit9, ∃ qL ∈ [Q3, Q21, Q111], (∀ i, W'.q i = ty qL i) ∧
    L2.CanonFrom (fun j : Fin 9 => ty qL j) W'.H 0 9 ∧ No9G.pre W'.H 9 ∈ leaves qL := by
  obtain ⟨σ, qL, hqL, hσ⟩ := W.exists_sorted
  obtain ⟨W', hq, hc⟩ := (W.relabel σ).exists_canon9
  have hq' : ∀ i, W'.q i = ty qL i := fun i => by rw [hq]; exact hσ i
  have ht : (W.relabel σ).q = fun j : Fin 9 => ty qL j := funext hσ
  rw [ht] at hc
  have hd : ∀ v : Fin 9, W'.H.degree v + ty qL v = 3 := fun v => by
    rw [degree_H, ← hq' v]; exact W'.hAcard v
  exact ⟨W', qL, hqL, hq', hc, leaves_complete W'.H qL hc hd⟩

theorem exists_leaf_chunk (d : ℕ) (hd9 : d ≤ 9) : ∃ W' : Wit9, ∃ qL ∈ [Q3, Q21, Q111], (∀ i, W'.q i = ty qL i) ∧
    ∃ k < (genL qL d).length, No9G.pre W'.H 9 ∈ ext qL (pfx qL d k) d (9 - d) := by
  obtain ⟨W', qL, hqL, hq', hc, -⟩ := W.exists_leaf
  have hd : ∀ v : Fin 9, W'.H.degree v + ty qL v = 3 := fun v => by
    rw [degree_H, ← hq' v]; exact W'.hAcard v
  obtain ⟨k, hk, -, hm⟩ := chunk_complete W'.H qL hc hd d hd9
  exact ⟨W', qL, hqL, hq', k, hk, hm⟩

end Wit9

end LeapsInBounds.Proofs.BookRamsey4722.No9
