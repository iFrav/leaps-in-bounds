module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Graph
public import LeapsInBounds.Proofs.BookRamsey4722.No9ClsSound
public import LeapsInBounds.Proofs.BookRamsey4722.No9Col
public import LeapsInBounds.Proofs.BookRamsey4722.No9Run.E3
public import LeapsInBounds.Proofs.BookRamsey4722.No9Run.E21
public import LeapsInBounds.Proofs.BookRamsey4722.No9Run.E111
public import LeapsInBounds.Proofs.BookRamsey4722.No9Run.T3
public import LeapsInBounds.Proofs.BookRamsey4722.No9Run.T21
public import LeapsInBounds.Proofs.BookRamsey4722.No9Run.T111

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9

open No9G No9B

theorem close (W1 : Wit9) (qL : List ℕ) (recs : List Rec) (tab : List (List ℕ × ℕ)) (k : ℕ)
    (hq : ∀ i, W1.q i = ty qL i) (hm : pre W1.H 9 ∈ ext qL (pfx qL 3 k) 3 (9 - 3))
    (hc : clsChunk qL (recs.map Rec.L) 3 k tab = true) (hd : ∀ R ∈ recs, deadB qL R.L = true) : False := by
  have hL : ∀ i j : Fin 9, adjL (pre W1.H 9) i j = if j ∈ W1.A i then 1 else 0 := fun i j => by
    rw [adjL_pre]; by_cases hij : j ∈ W1.A i <;> simp [Wit9.H_adj, hij]
  obtain ⟨R, hR, W2, hq2, hL2⟩ := cls_chunk W1 qL (recs.map Rec.L) 3 k tab _ hq hL hm hc
  obtain ⟨W3, e1, e2, -, hs⟩ := W2.exists_colsorted
  obtain ⟨R', hR', rfl⟩ := List.mem_map.1 hR
  exact not_deadB W3 qL R'.L (fun i => by rw [e1]; exact hq2 i) (fun i j => by rw [e2]; exact hL2 i j) hs
    (hd R' hR')

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

theorem no_regular_9 (hG : Valid G) (h : ∀ v, G.degree v = 9) : False := by
  obtain ⟨W⟩ := exists_wit9 hG h
  obtain ⟨W1, qL, hqL, hq1, k, hk, hm⟩ := W.exists_leaf_chunk 3 (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hqL
  rcases hqL with rfl | rfl | rfl
  · rw [show genL Q3 3 = genL qQ3 3 from rfl, N3.nch] at hk
    exact close W1 Q3 recsQ3 _ k hq1 hm (N3.cls k hk) N3.dead
  · rw [show genL Q21 3 = genL qQ21 3 from rfl, N21.nch] at hk
    exact close W1 Q21 recsQ21 _ k hq1 hm (N21.cls k hk) N21.dead
  · rw [show genL Q111 3 = genL qQ111 3 from rfl, N111.nch] at hk
    exact close W1 Q111 recsQ111 _ k hq1 hm (N111.cls k hk) N111.dead

end LeapsInBounds.Proofs.BookRamsey4722.No9
