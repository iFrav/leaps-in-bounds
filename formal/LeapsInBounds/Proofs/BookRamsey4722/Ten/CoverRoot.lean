module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Interface
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.Proofs.BookRamsey4722.TGlue Finset

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

def heavy : List (List ℕ) :=
  [[768, 192, 672, 400, 552, 84, 290, 14, 73, 21], [768, 192, 672, 400, 584, 324, 50, 14, 41, 21],
   [896, 832, 224, 208, 552, 276, 14, 13, 35, 19], [896, 832, 672, 208, 296, 84, 42, 13, 19, 7],
   [896, 608, 336, 176, 524, 266, 134, 73, 37, 19]]

def shp (r : ℕ) : List ℕ := heavy.getD (r - 1) []

def madj (m : List ℕ) (i j : Fin 10) : Bool := (m.getD i.val 0).testBit j.val

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

def LocIso (G : SimpleGraph (Fin 22)) (v : Fin 22) (m : List ℕ) : Prop :=
  ∃ f : Fin 10 → Fin 22, Function.Injective f ∧ (∀ i, G.Adj v (f i)) ∧ (∀ w, G.Adj v w → ∃ i, f i = w) ∧
    ∀ i j, G.Adj (f i) (f j) ↔ madj m i j = true

open Classical in

noncomputable def cls (G : SimpleGraph (Fin 22)) (v : Fin 22) : ℕ :=
  if LocIso G v (shp 5) then 5 else if LocIso G v (shp 4) then 4 else if LocIso G v (shp 3) then 3 else
  if LocIso G v (shp 2) then 2 else if LocIso G v (shp 1) then 1 else 0

theorem cls_le (v : Fin 22) : cls G v ≤ 5 := by
  unfold cls; split_ifs <;> omega

theorem cls_spec (v : Fin 22) (h : 1 ≤ cls G v) : LocIso G v (shp (cls G v)) := by
  unfold cls at h ⊢; split_ifs at h ⊢ <;> first | assumption | omega

theorem le_cls (v : Fin 22) {r : ℕ} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (h : LocIso G v (shp r)) : r ≤ cls G v := by
  unfold cls
  interval_cases r <;> split_ifs <;> omega

theorem exists_root (h : ∃ v, degR G v = 10) :
    ∃ u, degR G u = 10 ∧ (∀ v, degR G v = 10 → cls G u ≤ cls G v) ∧ (cls G u = 5 → IsLexRoot G u) := by
  classical
  set D := univ.filter fun v => degR G v = 10
  have hD : D.Nonempty := by obtain ⟨v, hv⟩ := h; exact ⟨v, by simp [D, hv]⟩
  obtain ⟨u0, hu0, hmin⟩ := D.exists_min_image (cls G) hD
  simp only [D, mem_filter, mem_univ, true_and] at hu0 hmin
  by_cases h5 : cls G u0 = 5
  · obtain ⟨u, hu⟩ := exists_lexRoot (G := G) h
    have hall : ∀ v, degR G v = 10 → cls G v = 5 := fun v hv => le_antisymm (cls_le v) (h5 ▸ hmin v hv)
    exact ⟨u, hu.1, fun v hv => by rw [hall u hu.1, hall v hv], fun _ => hu⟩
  · exact ⟨u0, hu0, hmin, fun h => absurd h h5⟩

def mdeg (m : List ℕ) (i : Fin 10) : ℕ := (univ.filter fun j => madj m i j = true).card

theorem heavy_deg2 : ∀ r ∈ [1, 2, 3, 4, 5], ∀ i : Fin 10, 2 ≤ mdeg (shp r) i := by decide
theorem heavy_deg3 : ∀ r ∈ [3, 4, 5], ∀ i : Fin 10, mdeg (shp r) i = 3 := by decide

theorem pet_mu1 : ∀ i j : Fin 10, i ≠ j → madj (shp 5) i j = false →
    (univ.filter fun k => madj (shp 5) i k = true ∧ madj (shp 5) j k = true).card = 1 := by decide

theorem codeg_shape {v : Fin 22} {m : List ℕ} {f : Fin 10 → Fin 22} (hinj : Function.Injective f)
    (hv : ∀ i, G.Adj v (f i)) (hs : ∀ w, G.Adj v w → ∃ i, f i = w) (hm : ∀ i j, G.Adj (f i) (f j) ↔ madj m i j = true)
    (i : Fin 10) : codeg G v (f i) = mdeg m i := by
  unfold codeg mdeg
  have : G.neighborFinset v ∩ G.neighborFinset (f i) = (univ.filter fun j => madj m i j = true).map ⟨f, hinj⟩ := by
    ext w
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨j, rfl⟩ := hs w h1
      exact ⟨j, (hm i j).1 h2, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hv j, (hm i j).2 hj⟩
  rw [this, card_map]

theorem codeg_symm (a b : Fin 22) : codeg G a b = codeg G b a := by
  unfold codeg; rw [inter_comm]

theorem codeg_of_cls {v w : Fin 22} (hc : 1 ≤ cls G v) (hvw : G.Adj v w) :
    2 ≤ codeg G v w ∧ (3 ≤ cls G v → codeg G v w = 3) := by
  obtain ⟨f, hinj, hv, hs, hm⟩ := cls_spec v hc
  obtain ⟨i, rfl⟩ := hs w hvw
  rw [codeg_shape hinj hv hs hm i]
  have h5 := cls_le (G := G) v
  constructor
  · have : cls G v ∈ [1, 2, 3, 4, 5] := by simp; omega
    exact heavy_deg2 _ this i
  · intro h3
    have : cls G v ∈ [3, 4, 5] := by simp; omega
    exact heavy_deg3 _ this i

theorem deg10 {v : Fin 22} : degR G v = 10 ↔ G.degree v = 10 := by
  rw [LeapsInBounds.Proofs.BookRamseyGen.degree_card]; omega

theorem factD_of (h : ∀ v, degR G v = 10 → 1 ≤ cls G v) : FactD G := by
  intro a b hab hd
  rcases hd with ha | hb
  · exact (codeg_of_cls (h a (deg10.2 ha)) hab).1
  · rw [codeg_symm]; exact (codeg_of_cls (h b (deg10.2 hb)) hab.symm).1

theorem factT_of (h : ∀ v, degR G v = 10 → 3 ≤ cls G v) : FactT G := by
  intro a b hab hd
  rcases hd with ha | hb
  · exact (codeg_of_cls (by have := h a (deg10.2 ha); omega) hab).2 (h a (deg10.2 ha))
  · rw [codeg_symm]
    exact (codeg_of_cls (by have := h b (deg10.2 hb); omega) hab.symm).2 (h b (deg10.2 hb))

theorem p1_of {s a b : Fin 22} (hc : cls G s = 5) (ha : G.Adj s a) (hb : G.Adj s b) (hab : a ≠ b)
    (hn : ¬ G.Adj a b) :
    (G.neighborFinset s ∩ G.neighborFinset a ∩ G.neighborFinset b).card = 1 := by
  have hl := cls_spec (G := G) s (by omega)
  rw [hc] at hl
  obtain ⟨f, hinj, hv, hs, hm⟩ := hl
  obtain ⟨i, rfl⟩ := hs a ha
  obtain ⟨j, rfl⟩ := hs b hb
  have hij : i ≠ j := fun h => hab (h ▸ rfl)
  have hnm : madj (shp 5) i j = false := by
    have := (hm i j).not.1 hn; simpa using this
  rw [← pet_mu1 i j hij hnm]
  have : G.neighborFinset s ∩ G.neighborFinset (f i) ∩ G.neighborFinset (f j) =
      (univ.filter fun k => madj (shp 5) i k = true ∧ madj (shp 5) j k = true).map ⟨f, hinj⟩ := by
    ext w
    simp only [mem_inter, SimpleGraph.mem_neighborFinset, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨k, rfl⟩ := hs w h1
      exact ⟨k, ⟨(hm i k).1 h2, (hm j k).1 h3⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      exact ⟨⟨hv k, (hm i k).2 hk1⟩, (hm j k).2 hk2⟩
  rw [this, card_map]

end LeapsInBounds.Proofs.BookRamsey4722.Ten
