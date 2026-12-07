module

public import LeapsInBounds.Proofs.BookRamsey711.RefTableA
public import LeapsInBounds.Proofs.BookRamsey711.RefTableB

/-!
# R(B_7, B_11) <= 37: the two histograms closed by refined classes

`16:3,17:34` (index 183) and `17:36,18:1` (index 69). Every vertex's key (degree, deficit) is one of those of the
admissible base states; the class totals and the budget `∑ rho = ∑ f(d)` leave the size vectors of the tables.
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711
open Finset

def KA : List (ℕ × ℕ) := [(16, 0), (16, 2), (17, 0), (17, 2), (17, 4)]
def KB : List (ℕ × ℕ) := [(17, 0), (17, 2), (18, 0)]

variable (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj]

/-- Number of vertices of degree `d`, as an integer sum over keys. -/
theorem key_deg_count (K : List (ℕ × ℕ)) (hK : K.Nodup) (hmem : ∀ u, keyOf G u ∈ K) (d : ℕ) :
    (#(univ.filter (fun u => G.degree u = d)) : ℤ) =
      (K.map (fun k => (if k.1 = d then 1 else 0) * (cntK G k : ℤ))).sum := by
  rw [← sum_key G K hK hmem (fun k => if k.1 = d then 1 else 0), card_filter]
  push_cast
  rfl

/-- The budget, regrouped by key: `∑_k (r_k - f(d_k)) n_k = 0`. -/
theorem key_budget (K : List (ℕ × ℕ)) (hK : K.Nodup) (hmem : ∀ u, keyOf G u ∈ K)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G 7) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ 11) :
    (K.map (fun k => ((k.2 : ℤ) - fZ k.1) * (cntK G k : ℤ))).sum = 0 := by
  rw [← sum_key G K hK hmem (fun k => (k.2 : ℤ) - fZ k.1)]
  simp only [keyOf, sum_sub_distrib]
  rw [sub_eq_zero, ← rhoAct_total37 G]
  exact sum_congr rfl (fun u _ => Int.toNat_of_nonneg (rhoAct_nonneg G red blue u))

theorem no183 : NoHist [0, 0, 3, 34, 0, 0, 0] := by
  intro G _ red blue hdeg hcount
  have F := fits_profOf G _ red blue hdeg hcount
  have hK : KA.Nodup := by decide
  have hmem : ∀ u, keyOf G u ∈ KA := key_mem G _ KA (by decide +kernel) F
  have c16 := key_deg_count G KA hK hmem 16
  have c17 := key_deg_count G KA hK hmem 17
  have bud := key_budget G KA hK hmem red blue
  rw [show #(univ.filter (fun u => G.degree u = 16)) = 3 from hcount 2 (by norm_num)] at c16
  rw [show #(univ.filter (fun u => G.degree u = 17)) = 34 from hcount 3 (by norm_num)] at c17
  obtain ⟨x0, h0⟩ : ∃ x, cntK G (16, 0) = x := ⟨_, rfl⟩
  obtain ⟨x1, h1⟩ : ∃ x, cntK G (16, 2) = x := ⟨_, rfl⟩
  obtain ⟨x2, h2⟩ : ∃ x, cntK G (17, 0) = x := ⟨_, rfl⟩
  obtain ⟨x3, h3⟩ : ∃ x, cntK G (17, 2) = x := ⟨_, rfl⟩
  obtain ⟨x4, h4⟩ : ∃ x, cntK G (17, 4) = x := ⟨_, rfl⟩
  simp only [KA, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2, h3, h4, fZ] at c16 c17 bud
  norm_num at c16 c17 bud
  have b1 : x1 ≤ 3 := by omega
  have b4 : x4 ≤ 5 := by omega
  obtain rfl : x0 = 3 - x1 := by omega
  obtain rfl : x3 = 11 - x1 - 2 * x4 := by omega
  obtain rfl : x2 = 34 - (11 - x1 - 2 * x4) - x4 := by omega
  have hle : x1 + 2 * x4 ≤ 11 := by omega
  interval_cases x1 <;> interval_cases x4 <;>
    first
    | omega
    | exact refined_close G refATable refATable_ok KA hK hmem (by decide) red blue (by
        simp [vecOf, KA, h0, h1, h2, h3, h4, refATable])

theorem no069 : NoHist [0, 0, 0, 36, 1, 0, 0] := by
  intro G _ red blue hdeg hcount
  have F := fits_profOf G _ red blue hdeg hcount
  have hK : KB.Nodup := by decide
  have hmem : ∀ u, keyOf G u ∈ KB := key_mem G _ KB (by decide +kernel) F
  have c17 := key_deg_count G KB hK hmem 17
  have c18 := key_deg_count G KB hK hmem 18
  have bud := key_budget G KB hK hmem red blue
  rw [show #(univ.filter (fun u => G.degree u = 17)) = 36 from hcount 3 (by norm_num)] at c17
  rw [show #(univ.filter (fun u => G.degree u = 18)) = 1 from hcount 4 (by norm_num)] at c18
  obtain ⟨x0, h0⟩ : ∃ x, cntK G (17, 0) = x := ⟨_, rfl⟩
  obtain ⟨x1, h1⟩ : ∃ x, cntK G (17, 2) = x := ⟨_, rfl⟩
  obtain ⟨x2, h2⟩ : ∃ x, cntK G (18, 0) = x := ⟨_, rfl⟩
  simp only [KB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, h2, fZ] at c17 c18 bud
  norm_num at c17 c18 bud
  obtain rfl : x0 = 18 := by omega
  obtain rfl : x1 = 18 := by omega
  obtain rfl : x2 = 1 := by omega
  exact refined_close G refBTable refBTable_ok KB hK hmem (by decide) red blue (by
    simp [vecOf, KB, h0, h1, h2, refBTable])

end LeapsInBounds.Proofs.BookRamsey711
