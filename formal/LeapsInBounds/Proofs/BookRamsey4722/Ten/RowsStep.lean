module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsChild
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.TabsSound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

open LeapsInBounds.Proofs.BookRamsey4722.Ten Finset

theorem encB_P {LO HI okm : Nat} {c : Nat → Nat} {st : St} {s : State} (h : EncB LO HI okm c st s) (r : Fin 10) :
    bit st.Pm r = decide (r ∈ s.P) := by
  rw [bit_eq, h.2.2.1 r]
  simp [uOf, r.isLt]

theorem cands_lt_gen {d : Dat} (hU : d.U < 2 ^ 2048) {Dp K brk r cs : Nat}
    (hc : candsOf d Dp K brk r = some cs) : cs < 2 ^ 2048 := by
  unfold candsOf at hc
  cases hm : masksFor d K r with
  | none => rw [hm] at hc; exact absurd hc (by simp)
  | some mm =>
    obtain ⟨m0, m1⟩ := mm
    rw [hm] at hc
    injection hc with hc; subst hc
    exact lt_of_le_of_lt (le_trans Nat.and_le_left (le_trans Nat.and_le_left (le_trans Nat.and_le_left
      Nat.and_le_right))) hU

set_option exponentiation.threshold 30000 in
theorem cU_lt : cU < 2 ^ 2048 := by rw [cU_eq]; exact Nat.sub_lt (Nat.two_pow_pos _) (by omega)

theorem cands_lt_mkDat {adj deg : List Nat} {LO HI ok8 ok9 ok10 : Nat} {auts : List (List Nat)} {cap : Nat}
    {Dp K brk r cs : Nat} (hc : candsOf (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) Dp K brk r = some cs) :
    cs < 2 ^ 2048 :=
  cands_lt_gen (d := mkDat adj deg LO HI ok8 ok9 ok10 auts cap) (show cU < 2 ^ 2048 from cU_lt) hc

theorem mskF_inter {n : Nat} (A B : Finset (Fin n)) : mskF (A ∩ B) = mskF A &&& mskF B := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, tbit_mskF, tbit_mskF, tbit_mskF]
  by_cases hi : i < n
  · simp [hi]
  · simp [hi]

theorem card_cnt11 (S : Finset (Fin 11)) : S.card = cnt11 (mskF S) := by
  have h1 : S.card = ∑ w : Fin 11, ((mskF S).testBit w).toNat := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_subset (Finset.subset_univ S)]
    · apply Finset.sum_congr rfl; intro w hw; rw [tbit_mskF_fin]; simp [hw]
    · intro w _ hw; rw [tbit_mskF_fin]; simp [hw]
  rw [h1, Fin.sum_univ_eq_sum_range (fun w => ((mskF S).testBit w).toNat) 11, cnt11, ← List.sum_toFinset]
  · rfl
  · exact List.nodup_range

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
