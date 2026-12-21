module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsSpec

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

open LeapsInBounds.Proofs.BookRamsey4722.Ten Finset Tabs Chunk

theorem getL_map_rowAt (f : Rw → ℕ) (hf : f ⟨0, 0, 0, 0⟩ = 0) :
    ∀ (rows : List Rw) (i : ℕ), getL (rows.map f) i = f (rowAt rows i)
  | [], _ => by simp [getL, rowAt, hf]
  | _ :: _, 0 => rfl
  | _ :: rows, i + 1 => getL_map_rowAt f hf rows i

theorem enc_setOf {a : ℕ} (ha : a < 1024) : Tabs.enc (setOf a : Finset (Fin 10)) = a := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Tabs.testBit_enc]
  by_cases hj : j < 10
  · simp [hj, setOf]
  · have : a.testBit j = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha
      (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 10 ≤ j)))
    simp [hj, this]

theorem aut_parts {rows : List Rw} {e : List ℕ} {σ : List ℕ} (h : autOK rows e σ = true) :
    (∀ i < 10, σ.getD i 0 < 10) ∧ ∀ i < 10, ∀ j < 10, σ.getD i 0 = σ.getD j 0 → i = j := by
  have hA := (all10_iff _).1 h
  constructor
  · intro i hi
    have := hA i hi
    simp only [Bool.and_eq_true, Nat.blt_eq] at this
    exact this.1.1
  · intro i hi j hj hij
    have := hA i hi
    simp only [Bool.and_eq_true, all10_iff] at this
    have h2 := (this.2 j hj).1
    simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at h2
    rcases h2 with h2 | h2
    · exact h2
    · exact absurd hij (Nat.ne_of_beq_eq_false h2)

set_option exponentiation.threshold 30000 in

theorem stepSpec_ent (x : Ent) (sx sn : List (ℕ × ℕ)) (hx : x.ok = true) :
    ∃ S : StepSpec (x.datW sx sn) x.inst x.tab x.autsD, S.Enc x.s0 s0 := by
  obtain ⟨-, hA, hD, hC, htab, haut, -⟩ := Ent.ok_fields hx
  have htab' := htab
  simp only [tabOK, Bool.and_eq_true] at htab'
  obtain ⟨⟨⟨⟨hwf, hrows⟩, -⟩, -⟩, -⟩ := htab'
  obtain ⟨hokm3, hok8, hok9, hok10⟩ := tab_ok_lt htab
  have hok : x.ok8 < 2 ^ 1024 ∧ x.ok9 < 2 ^ 1024 ∧ x.ok10 < 2 ^ 1024 := ⟨hok8, hok9, hok10⟩
  set I := x.inst with hI
  set okm := x.ok8 ||| x.ok9 ||| x.ok10
  set c : ℕ → ℕ := fun j => getL x.cs j

  have hwfp := wf_parts hwf
  have hadj : ∀ i : Fin 10, (packL 10 x.adj >>> (10 * i.val)) &&& 1023 = Tabs.enc (I.H i) := by
    intro i
    rw [hA, show (1023 : ℕ) = 2 ^ 10 - 1 by norm_num,
      packL_get (by omega) _ i (fun j hj => by
        rw [getL_map_rowAt _ rfl]; exact (hwfp.2.1 j (by omega)).1),
      getL_map_rowAt _ rfl]
    show (rowAt x.rows i).a = Tabs.enc (setOf (rowAt x.rows i).a)
    rw [enc_setOf (hwfp.2.1 i i.isLt).1]
  have hdeg : ∀ i : Fin 10, (packL 4 x.deg >>> (4 * i.val)) &&& 15 = I.d i := by
    intro i
    rw [hD, show (15 : ℕ) = 2 ^ 4 - 1 by norm_num,
      packL_get (by omega) _ i (fun j hj => by
        rw [getL_map_rowAt _ rfl]; have := (rows_parts hrows (show j < 10 by omega)).1; omega),
      getL_map_rowAt _ rfl]
    exact row_d hrows i.isLt
  have hcI : ∀ j : Fin 10, (c j : ℤ) = I.c j := by
    intro j
    show ((getL x.cs j : ℕ) : ℤ) = _
    rw [hC, getL_map_rowAt _ rfl]
    exact row_c hwf hrows j.isLt
  have hokf : ∀ f M, M ∈ x.tab.okmf f → (Tabs.okOf x.ok8 x.ok9 x.ok10 f).testBit (Tabs.enc M) = true := by
    intro f M hM; simpa [Ent.tab, tabOf] using hM
  have hokm : ∀ f ∈ ({8, 9, 10} : Finset ℕ), ∀ M ∈ x.tab.okmf f, okm.testBit (Tabs.enc M) = true := by
    intro f hf M hM
    have h := hokf f M hM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    simp only [okm, Nat.testBit_or, Bool.or_eq_true]
    rcases hf with rfl | rfl | rfl <;> simp_all [Tabs.okOf]
  have h14 : ∀ i j : Fin 10, i ≠ j → tab4 x.HI i j ≤ 14 := tab_hi14 htab
  have hhi' : ∀ r : Fin 10, ∀ j < 10, j ≠ r.val → tab4 x.HI r.val j < 15 := by
    intro r j hj hjr
    have := h14 r ⟨j, hj⟩ (fun e => hjr (by have := congrArg Fin.val e; simp at this; omega))
    exact Nat.lt_succ_of_le this
  have hb : ∀ sg ∈ x.auts, ∀ i < 10, sg.getD i 0 < 10 :=
    fun sg hsg => (aut_parts (List.all_eq_true.1 haut sg hsg)).1
  have hinj : ∀ sg ∈ x.auts, ∀ i < 10, ∀ j < 10, sg.getD i 0 = sg.getD j 0 → i = j :=
    fun sg hsg => (aut_parts (List.all_eq_true.1 haut sg hsg)).2
  refine ⟨⟨EncS x.LO x.HI okm c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  ·
    intro st s hE r; exact encB_P hE.1 r
  ·
    intro st s r hE _ h
    rw [Ent.datW, mkDatX_eq, candsOf_SX] at h
    exact close_none hokm hE.1 h
  ·
    intro st s r cs hE hr h x' hx' ht hb'
    rw [Ent.datW, mkDatX_eq, candsOf_SX] at h
    exact cands_drop_mkDat hE.1 hr hokm hcI h x' hx' ht hb'
  ·
    intro st s r cs _ h
    rw [Ent.datW, mkDatX_eq, candsOf_SX] at h
    exact cands_lt_mkDat h
  ·
    intro st s r hE hr x' hg
    rw [Ent.datW, mkDatX_eq, childSt_SX] at hg
    exact close_dead (fun _ _ => rfl) (fun _ _ => rfl) hcI h14 hE.1 hr x' hg
  ·
    intro st s r hE hr x' _ hs
    rw [Ent.datW, mkDatX_eq, childSt_SX, symOk_SX] at hs
    exact close_lex hb hinj hE.1 hr x' hs
  ·
    intro st s r hE hr x' _ _
    rw [Ent.datW, mkDatX_eq, childSt_SX]
    refine ⟨child_encB hE.1 hr x' (hhi' r), fun i hi => ?_⟩
    have hir : i ≠ r := fun e => hi (e ▸ Finset.mem_insert_self _ _)
    have hiP : i ∉ s.P := fun h => hi (Finset.mem_insert_of_mem h)
    simp [State.place, Function.update_of_ne hir, hE.2 i hiP]
  ·
    intro st s hE hP h
    rw [Ent.datW, mkDatX_eq, fullOK_SX] at h
    exact close_full hadj hdeg hokf hE.1 hP h
  ·
    intro st s hE hP h
    exact star_mkDat hadj hdeg hok hE.1 hP h
  ·
    intro st s hE; exact encS_key hE
  ·
    exact ⟨enc_s0B hokm3, fun i _ => rfl⟩

theorem stepOK : StepOK := fun x sx sn hx => stepSpec_ent x sx sn hx

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
