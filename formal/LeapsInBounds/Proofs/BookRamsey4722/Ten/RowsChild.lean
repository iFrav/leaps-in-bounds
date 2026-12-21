module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsEnc
public import Mathlib.Combinatorics.Colex

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

open LeapsInBounds.Proofs.BookRamsey4722.Ten Finset

theorem tbit_mskF {n : Nat} (S : Finset (Fin n)) (i : Nat) :
    (mskF S).testBit i = decide (∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ S) := by
  have h := Finset.toFinset_bitIndices_sum_two_pow (S.map Fin.valEmbedding)
  have : (mskF S).testBit i = true ↔ i ∈ S.map Fin.valEmbedding := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, mskF, h]
  by_cases hm : ∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ S
  · rw [decide_eq_true hm]
    obtain ⟨hi, hm⟩ := hm
    exact this.2 (Finset.mem_map.2 ⟨_, hm, rfl⟩)
  · rw [decide_eq_false hm]
    rcases hb : (mskF S).testBit i
    · rfl
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 (this.1 hb)
      exact absurd ⟨j.isLt, hj⟩ hm

theorem tbit_mskF_fin {n : Nat} (S : Finset (Fin n)) (i : Fin n) : (mskF S).testBit i = decide (i ∈ S) := by
  rw [tbit_mskF]; simp

theorem mskF_lt' {n : Nat} (S : Finset (Fin n)) : mskF S < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [tbit_mskF]; simp only [decide_eq_false_iff_not, not_exists]; intro h; omega

theorem xOf_lt' (s : State) (i : Nat) : xOf s i < 2048 := by
  unfold xOf; split
  · exact mskF_lt' _
  · norm_num

theorem uOf_place (s : State) (r : Fin 10) (x : Finset (Fin 11)) : uOf (s.place r x) = uAfter (uOf s) r.val := by
  funext j
  simp only [uOf, uAfter, State.place, Finset.mem_insert]
  by_cases hj : j = r.val
  · subst hj; simp
  · have : (j == r.val) = false := by simp [hj]
    rw [this, Bool.not_false, Bool.and_true]
    congr 1
    apply decide_eq_decide.mpr; constructor
    · rintro ⟨h, h1 | h1⟩
      · exact absurd (congrArg Fin.val h1) hj
      · exact ⟨h, h1⟩
    · rintro ⟨h, h1⟩; exact ⟨h, Or.inr h1⟩

theorem xOf_place (s : State) (r : Fin 10) (x : Finset (Fin 11)) :
    xOf (s.place r x) = xAfter (xOf s) r.val (mskF x) := by
  funext j
  simp only [xOf, xAfter, State.place]
  by_cases hj : j = r.val
  · subst hj; simp
  · rw [ite_eq_right hj]
    split
    · rename_i h
      rw [Function.update_of_ne (fun e => hj (congrArg Fin.val e))]
    · rfl

theorem uOf_r' {s : State} {r : Fin 10} (hr : r ∉ s.P) : uOf s r.val = true := by
  simp only [uOf, Bool.not_eq_true', decide_eq_false_iff_not, not_exists]
  intro h hm; exact hr hm

theorem child_encB {adj deg : List Nat} {LO HI ok8 ok9 ok10 : Nat} {auts : List (List Nat)} {cap : Nat}
    {okm : Nat} {c : Nat → Nat} {st : St} {s : State} {r : Fin 10}
    (hE : EncB LO HI okm c st s) (hr : r ∉ s.P) (x : Finset (Fin 11))
    (hhi : ∀ j < 10, j ≠ r.val → tab4 HI r.val j < 15) :
    EncB LO HI okm c (childSt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) st r (mskF x)) (s.place r x) := by
  obtain ⟨hL, hG, hP, hXP, hD, hB, hK, hIN, hC⟩ := hE
  have hu := uOf_r' hr
  have hr10 := r.isLt
  have hx := mskF_lt' x
  unfold EncB
  rw [uOf_place, xOf_place]
  refine ⟨LOK_step hL hr10 hu, GOK_step hG hr10 hu, PmOK_step hP hr10, XPOK_step hXP hr10 hu hx,
    DpOK_step (adj := adj) (deg := deg) (ok8 := ok8) (ok9 := ok9) (ok10 := ok10) (auts := auts) (cap := cap)
      hL hD hr10 hu hhi,
    BrkOK_step hB, KOK_step hK hr10 hu, INB_step hIN hXP hP hr10 hu hx (xOf_lt' s), COK_step hC hr10 hu hx⟩

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
