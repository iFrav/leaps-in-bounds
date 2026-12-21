module

public import LeapsInBounds.Proofs.BookRamsey4722.No11
public import LeapsInBounds.Proofs.BookRamsey4722.No8418
public import LeapsInBounds.Proofs.BookRamsey4722.No8220
import Mathlib.Tactic

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Earlier

open Finset LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.BookRamsey LeapsInBounds.Proofs.BookRamsey4722

set_option linter.concreteInstances false

structure Regions : Prop where
  no7 : ∀ (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj], Valid G →
    (∀ v, 7 ≤ G.degree v ∧ G.degree v ≤ 10) → ∀ v, 8 ≤ G.degree v
  thmT : ∀ (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj], Valid G →
    (∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) → ∀ u, G.degree u = 10 → False
  reg9 : ∀ (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj], Valid G → (∀ v, G.degree v = 9) → False

def suppIn (S vals hv : List ℕ) : Bool :=
  (List.range vals.length).all fun i => decide (hv.getD i 0 = 0) || decide (vals.getD i 0 ∈ S)

def cntIs (d k : ℕ) (vals hv : List ℕ) : Bool :=
  (List.range vals.length).any fun i => decide (vals.getD i 0 = d) && decide (hv.getD i 0 = k)

def cntGe (d k : ℕ) (vals hv : List ℕ) : Bool :=
  (List.range vals.length).any fun i => decide (vals.getD i 0 = d) && decide (k ≤ hv.getD i 0)

section Sound

variable {vals hv : List ℕ} {G : SimpleGraph (Fin Cell.N)} [DecidableRel G.Adj]

theorem supp_sound {S : List ℕ} (hvals : ∀ u, G.degree u ∈ vals)
    (hcnt : ∀ i < vals.length, #(univ.filter (fun u => G.degree u = vals.getD i 0)) = hv.getD i 0)
    (h : suppIn S vals hv = true) (u : Fin Cell.N) : G.degree u ∈ S := by
  simp only [suppIn, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp (hvals u)
  have gj : vals.getD j 0 = G.degree u := by simp [List.getD_eq_getElem?_getD, hj, hjx]
  rcases h j hj with h0 | hS
  · have c := hcnt j hj
    have pos : 0 < #(univ.filter (fun w => G.degree w = vals.getD j 0)) :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, gj.symm⟩⟩
    omega
  · rw [← gj]; exact hS

theorem cnt_sound {d k : ℕ}
    (hcnt : ∀ i < vals.length, #(univ.filter (fun u => G.degree u = vals.getD i 0)) = hv.getD i 0)
    (h : cntIs d k vals hv = true) : #(univ.filter (fun u => G.degree u = d)) = k := by
  simp only [cntIs, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨i, hi, hd, hk⟩ := h
  have c := hcnt i hi
  rw [hd, hk] at c; exact c

theorem cntGe_sound {d k : ℕ}
    (hcnt : ∀ i < vals.length, #(univ.filter (fun u => G.degree u = vals.getD i 0)) = hv.getD i 0)
    (h : cntGe d k vals hv = true) : k ≤ #(univ.filter (fun u => G.degree u = d)) := by
  simp only [cntGe, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨i, hi, hd, hk⟩ := h
  have c := hcnt i hi
  rw [hd] at c; omega

theorem exists_deg {d : ℕ} (h : 1 ≤ #(univ.filter (fun u => G.degree u = d))) : ∃ u, G.degree u = d := by
  obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < #(univ.filter (fun u => G.degree u = d)))
  exact ⟨u, (mem_filter.mp hu).2⟩

end Sound

def regionCheck (vals hv : List ℕ) : Bool :=
  no11Check vals hv || (suppIn [8, 9, 10] vals hv && cntGe 10 1 vals hv) ||
    (suppIn [7, 8, 9, 10] vals hv && cntGe 7 1 vals hv) || suppIn [9] vals hv ||
    (suppIn [8, 9] vals hv && cntIs 8 4 vals hv) || (suppIn [8, 9] vals hv && cntIs 8 2 vals hv)

theorem regionCheck_sound (H : Regions) (vals hv : List ℕ) (h : regionCheck vals hv = true) :
    NoHist vals hv := by
  simp only [regionCheck, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with (((((h | ⟨hs, hc⟩) | ⟨hs, hc⟩) | hs) | ⟨hs, hc⟩) | ⟨hs, hc⟩)
  · exact noHist_no11 m_eq n_eq N_eq vals hv h
  · intro G _ red blue hvals hcnt
    have s := supp_sound hvals hcnt hs
    obtain ⟨u, hu⟩ := exists_deg (cntGe_sound hcnt hc)
    refine H.thmT G ⟨red, blue⟩ (fun v => ?_) u hu
    have := s v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    constructor <;> omega
  · intro G _ red blue hvals hcnt
    have s := supp_sound hvals hcnt hs
    obtain ⟨u, hu⟩ := exists_deg (cntGe_sound hcnt hc)
    have h8 := H.no7 G ⟨red, blue⟩ (fun v => by
      have := s v
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      constructor <;> omega) u
    omega
  · intro G _ red blue hvals hcnt
    have s := supp_sound hvals hcnt hs
    exact H.reg9 G ⟨red, blue⟩ fun v => by
      have := s v
      simpa using this
  · intro G _ red blue hvals hcnt
    have s := supp_sound hvals hcnt hs
    exact No8418.no8418 (G := G) ⟨red, blue⟩ (fun v => by
      have := s v
      simpa using this) (cnt_sound hcnt hc)
  · intro G _ red blue hvals hcnt
    have s := supp_sound hvals hcnt hs
    have c := cnt_sound hcnt hc
    obtain ⟨u, v, huv, hP⟩ := card_eq_two.mp c
    have mem : ∀ x, G.degree x = 8 ↔ x = u ∨ x = v := fun x => by
      have := Finset.ext_iff.mp hP x
      simpa using this
    refine No8220.no8220 (G := G) (u := u) (v := v) ⟨red, blue⟩ huv ((mem u).2 (Or.inl rfl))
      ((mem v).2 (Or.inr rfl)) fun x hu hv => ?_
    have := s x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h
    · exact absurd ((mem x).1 h) (by simp [hu, hv])
    · exact h

end LeapsInBounds.Proofs.BookRamsey4722.Earlier
