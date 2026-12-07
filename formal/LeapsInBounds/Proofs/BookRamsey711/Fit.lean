module

public import LeapsInBounds.Proofs.BookRamsey711.Checker
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# R(B_7, B_11) <= 37: a graph on 37 vertices fits the profile of its degree histogram

The histogram is a vector over the degrees `14, ..., 20`; the classes of the profile are the degrees with a positive
count, in increasing order, and a vertex's class is the index of its degree. A checked certificate for that profile
then rules the histogram out (`no_hist`).
-/

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey711
open Finset

/-- Indices `i < 7` with a positive count (degree `14 + i`). -/
def present (hv : List ℕ) : List ℕ := (List.range 7).filter (fun i => 0 < hv.getD i 0)

/-- The profile of a degree histogram over `14, ..., 20` (classes = degrees with positive count, deficits free). -/
def profOf (hv : List ℕ) : Prof :=
  ⟨(present hv).map (· + 14), (present hv).map (fun i => hv.getD i 0), (present hv).map (fun _ => none)⟩

theorem present_nodup (hv : List ℕ) : (present hv).Nodup := List.nodup_range.filter _

theorem profOf_deg_nodup (hv : List ℕ) : (profOf hv).deg.Nodup :=
  (present_nodup hv).map (fun _ _ h => by omega)

theorem profOf_k (hv : List ℕ) : (profOf hv).k = (present hv).length := by simp [profOf, Prof.k]

theorem present_length (hv : List ℕ) : (present hv).length ≤ 7 :=
  (List.length_filter_le _ _).trans (by simp)

theorem degree_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    degR G u = (G.degree u : ℤ) := by
  rw [degR_card, ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

variable (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj]

/-- The class of a vertex: the index of its degree among the present degrees. -/
def clOf (hv : List ℕ) (u : Fin 37) : ℕ := (profOf hv).deg.idxOf (G.degree u)

theorem fits_profOf (hv : List ℕ) (red : ¬ LeapsInBounds.BookRamsey.HasBook G 7)
    (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ 11) (hdeg : ∀ u, 14 ≤ G.degree u ∧ G.degree u ≤ 20)
    (hcount : ∀ i < 7, #(univ.filter (fun u => G.degree u = 14 + i)) = hv.getD i 0) :
    Fits G (profOf hv) (clOf G hv) := by
  have nd := profOf_deg_nodup hv
  -- every degree is present
  have mem : ∀ u, G.degree u ∈ (profOf hv).deg := by
    intro u
    obtain ⟨h1, h2⟩ := hdeg u
    simp only [profOf, List.mem_map]
    refine ⟨G.degree u - 14, ?_, by omega⟩
    simp only [present, List.mem_filter, List.mem_range, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [← hcount _ (by omega)]
    exact card_pos.mpr ⟨u, by simp only [mem_filter, mem_univ, true_and]; omega⟩
  have hcl : ∀ v, clOf G hv v < (profOf hv).k := fun v => List.idxOf_lt_length_iff.mpr (mem v)
  -- the class of `v` is `b` iff the degree of `v` is the `b`-th present degree
  have iff : ∀ v (b : ℕ) (hb : b < (profOf hv).deg.length),
      clOf G hv v = b ↔ G.degree v = (profOf hv).deg[b] := by
    intro v b hb
    constructor
    · intro h; subst h; exact (List.getElem_idxOf (hcl v)).symm
    · intro h; rw [clOf, h]; exact nd.idxOf_getElem b hb
  refine ⟨?_, hcl, ?_, ?_, by simp [NV], red, blue, ?_⟩
  · rw [profOf_k]; have := present_length hv; omega
  · intro b hb
    have hb' : b < (profOf hv).deg.length := hb
    rw [filter_congr (fun v _ => iff v b hb')]
    have hbp : b < (present hv).length := by simpa [profOf] using hb'
    have e : (profOf hv).deg[b] = 14 + (present hv)[b] := by simp [profOf]; omega
    have hi : (present hv)[b] < 7 := by
      have := List.getElem_mem hbp
      simp only [present, List.mem_filter, List.mem_range] at this; exact this.1
    rw [e, hcount _ hi]
    simp [Prof.h, profOf, List.getD_eq_getElem?_getD, hbp]
  · intro u
    have hu : (profOf hv).deg.idxOf (G.degree u) < (profOf hv).deg.length := hcl u
    rw [degree_card, Prof.d, clOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some,
      List.getElem_idxOf]
  · intro u r h
    rw [Prof.r, List.getD_eq_getElem?_getD] at h
    simp only [profOf, List.getElem?_map] at h
    have key : ∀ (o : Option ℕ), (o.map (fun _ => (none : Option ℕ))).getD none ≠ some r := by
      intro o; cases o <;> simp
    exact absurd h (key _)

/-- A checked certificate for the profile of `hv` rules out every graph with histogram `hv`. -/
theorem no_hist (hv : List ℕ) {c : Cert} (hc : certOk (profOf hv) [] c = true)
    (red : ¬ LeapsInBounds.BookRamsey.HasBook G 7) (blue : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ 11)
    (hdeg : ∀ u, 14 ≤ G.degree u ∧ G.degree u ≤ 20)
    (hcount : ∀ i < 7, #(univ.filter (fun u => G.degree u = 14 + i)) = hv.getD i 0) : False :=
  cert_rules_out G (fits_profOf G hv red blue hdeg hcount) hc

/-- No graph with no red `B_7` and no blue `B_11` on 37 vertices has degree histogram `hv` (over `14, ..., 20`). -/
def NoHist (hv : List ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin 37)) [DecidableRel G.Adj], ¬ LeapsInBounds.BookRamsey.HasBook G 7 →
    ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ 11 → (∀ u, 14 ≤ G.degree u ∧ G.degree u ≤ 20) →
    (∀ i < 7, #(univ.filter (fun u => G.degree u = 14 + i)) = hv.getD i 0) → False

theorem noHist_of_cert (hv : List ℕ) {c : Cert} (hc : certOk (profOf hv) [] c = true) : NoHist hv :=
  fun G _ red blue hdeg hcount => no_hist G hv hc red blue hdeg hcount

end LeapsInBounds.Proofs.BookRamsey711
