module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Cls
public import LeapsInBounds.Proofs.BookRamsey4722.No9Sort

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9

open Finset No9G

theorem cls_relabel (W : Wit9) (qL L σ R : List ℕ) (hq : ∀ i, W.q i = ty qL i)
    (hL : ∀ i j : Fin 9, adjL L i j = if j ∈ W.A i then 1 else 0) (h : leafOk qL L σ R = true) :
    ∃ W' : Wit9, (∀ i, W'.q i = ty qL i) ∧ ∀ i j : Fin 9, adjL R i j = if j ∈ W'.A i then 1 else 0 := by
  simp only [leafOk, injOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at h
  obtain ⟨hinj, hall⟩ := h
  let f : Fin 9 → Fin 9 := fun i => ⟨pv σ i, Nat.mod_lt _ (by omega)⟩
  have finj : Function.Injective f := by
    intro i j e
    have e' : pv σ i = pv σ j := congrArg Fin.val e
    rcases hinj i i.isLt j j.isLt with h | h
    · exact Fin.ext h
    · exact absurd e' h
  let P : Equiv.Perm (Fin 9) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj)
  have hP : ∀ i : Fin 9, ((P i : Fin 9) : ℕ) = pv σ i := fun _ => rfl
  refine ⟨W.relabel P, fun i => ?_, fun i j => ?_⟩
  · change W.q (P i) = ty qL i
    rw [hq, hP]
    exact (hall i i.isLt).1
  · change adjL R i j = if j ∈ Wit9.pre P (W.A (P i)) then 1 else 0
    simp only [Wit9.mem_pre]
    rw [← hL, hP, hP]
    exact ((hall i i.isLt).2 j j.isLt).symm

theorem cls_chunk (W : Wit9) (qL : List ℕ) (reps : List (List ℕ)) (d k : ℕ) (tab : List (List ℕ × ℕ)) (L : List ℕ)
    (hq : ∀ i, W.q i = ty qL i) (hL : ∀ i j : Fin 9, adjL L i j = if j ∈ W.A i then 1 else 0)
    (hmem : L ∈ ext qL (pfx qL d k) d (9 - d)) (hc : clsChunk qL reps d k tab = true) :
    ∃ R ∈ reps, ∃ W' : Wit9, (∀ i, W'.q i = ty qL i) ∧ ∀ i j : Fin 9, adjL R i j = if j ∈ W'.A i then 1 else 0 := by
  simp only [clsChunk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hlen, hall⟩ := hc
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hmem
  have hn' : n < tab.length := hlen ▸ hn
  have hz : ((ext qL (pfx qL d k) d (9 - d))[n], tab[n]) ∈ (ext qL (pfx qL d k) d (9 - d)).zip tab := by
    rw [List.mem_iff_getElem]
    exact ⟨n, by simp [hn, hn'], by simp⟩
  obtain ⟨hr, hok⟩ := hall _ hz
  refine ⟨reps.getD tab[n].2 [], ?_, cls_relabel W qL _ _ _ hq hL hok⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
  exact List.getElem_mem hr

end LeapsInBounds.Proofs.BookRamsey4722.No9
