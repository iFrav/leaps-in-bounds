module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverL
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverMain

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open Tabs

set_option linter.concreteInstances false

theorem adj_instOfKey (x : ℕ) (i : Fin 10) : (instOfKey x).adj i = (masksOf (x / 65536)).getD i.val 0 := by
  simp [instOfKey, instOf, rowAt, rowsOf, List.getD_eq_getElem?_getD]

theorem fact_instOfKey (x : ℕ) : (instOfKey x).fact = factOf (x / 65536) := rfl
theorem pet_instOfKey (x : ℕ) : (instOfKey x).pet = (factOf (x / 65536) == 3) := rfl

theorem masks_named : masksOf 1355 = shp 1 ∧ masksOf 1353 = shp 2 ∧ masksOf 1421 = shp 3 ∧ masksOf 1418 = shp 4 ∧
    masksOf 1427 = shp 5 := by decide

theorem isShape_of {x r k : ℕ} (hk : x / 65536 = k) (hm : masksOf k = shp r) : IsShape (instOfKey x) r :=
  fun i => by rw [adj_instOfKey, hk, hm]

theorem factCodeOK_L : FactCodeOK L := by
  intro I hI
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hI
  obtain ⟨m1, m2, m3, m4, m5⟩ := masks_named
  set k := x / 65536 with hk
  have hf : ∀ c, (instOfKey x).fact = c → factOf k = c := fun c h => by rw [← h, fact_instOfKey]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := hf 1 h; unfold factOf at this
    by_cases a : k = 1355
    · exact Or.inl (isShape_of hk.symm (a ▸ m1))
    · by_cases b : k = 1353
      · exact Or.inr (isShape_of hk.symm (b ▸ m2))
      · simp only [a, b, or_self, ite_false] at this; split_ifs at this <;> omega
  · have := hf 2 h; unfold factOf at this
    by_cases a : k = 1421
    · exact Or.inl (isShape_of hk.symm (a ▸ m3))
    · by_cases b : k = 1418
      · exact Or.inr (isShape_of hk.symm (b ▸ m4))
      · simp only [a, b, or_self, ite_false] at this; split_ifs at this <;> omega
  · have := hf 3 h; unfold factOf at this
    by_cases a : k = 1427
    · exact isShape_of hk.symm (a ▸ m5)
    · simp only [a, ite_false] at this; split_ifs at this <;> omega
  · rw [pet_instOfKey, beq_iff_eq] at h
    have h3 : factOf k = 3 := h
    unfold factOf at h3
    by_cases a : k = 1427
    · exact isShape_of hk.symm (a ▸ m5)
    · simp only [a, ite_false] at h3; split_ifs at h3 <;> omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten
