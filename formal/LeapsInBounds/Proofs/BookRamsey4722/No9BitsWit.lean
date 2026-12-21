module

public import LeapsInBounds.Proofs.BookRamsey4722.No9BitsSound
public import LeapsInBounds.Proofs.BookRamsey4722.No9ChkSound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9

open Finset No9B

theorem tbit_sum (s : Finset ℕ) (k : ℕ) : (∑ x ∈ s, 2 ^ x).testBit k = decide (k ∈ s) := by
  have h : (∑ x ∈ s, 2 ^ x).testBit k = true ↔ k ∈ s := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow]
  apply Bool.eq_iff_iff.2; simp [h]

def msk {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ x ∈ S.map Fin.valEmbedding, 2 ^ x

theorem msk_bit {n : ℕ} (S : Finset (Fin n)) (k : Fin n) : (msk S).testBit k = decide (k ∈ S) := by
  rw [msk, tbit_sum]
  congr 1
  apply propext
  simp only [mem_map, Fin.valEmbedding_apply]
  exact ⟨fun ⟨a, h, e⟩ => Fin.ext e ▸ h, fun h => ⟨k, h, rfl⟩⟩

theorem msk_bit_ge {n : ℕ} (S : Finset (Fin n)) {k : ℕ} (hk : n ≤ k) : (msk S).testBit k = false := by
  rw [msk, tbit_sum, decide_eq_false_iff_not]
  simp only [mem_map, Fin.valEmbedding_apply, not_exists, not_and]
  intro a _ e; have := a.isLt; omega

theorem msk_lt {n : ℕ} (S : Finset (Fin n)) : msk S < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun _ hi => msk_bit_ge S hi

theorem card_inter_fin {n : ℕ} (S T : Finset (Fin n)) :
    (S ∩ T).card = ∑ k ∈ range n, ((msk S).testBit k && (msk T).testBit k).toNat := by
  rw [Finset.sum_range, card_inter_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [msk_bit, msk_bit]
  by_cases a : k ∈ S <;> by_cases b : k ∈ T <;> simp [a, b]

theorem getN_eq : ∀ (l : List ℕ) (n : ℕ), getN l n = l.getD n 0
  | [], _ => by simp [getN]
  | _ :: _, 0 => rfl
  | _ :: as, n + 1 => by simp [getN, getN_eq as n]

theorem mkCst_U : mkCst.U = UN := rfl
theorem mkCst_Ps : mkCst.Ps = PSc := rfl
theorem mkCst_Ws : mkCst.Ws = WSc := rfl

theorem Ps_get {k : ℕ} (hk : k < 12) : getN PSc k = pset 12 k := by
  rw [getN_eq, PSc]; simp [hk]

theorem U_bit (y : ℕ) : UN.testBit y = decide (y < 4096) := by
  have h : ∀ n y : ℕ, (Nat.sub (Nat.shiftLeft 1 n) 1).testBit y = decide (y < n) := fun n y => by
    rw [sl]; exact Nat.testBit_two_pow_sub_one n y
  rw [UN]; exact h 4096 y

theorem hU : ∀ y < 4096, UN.testBit y = true := fun y hy => by rw [U_bit]; simpa using hy

def pc (x y : ℕ) : ℕ := ∑ k ∈ range 12, (x.testBit k && y.testBit k).toNat

theorem pc_le (x y : ℕ) : pc x y ≤ 12 := by
  have : ∀ k ∈ range 12, (x.testBit k && y.testBit k).toNat ≤ 1 := fun k _ => Bool.toNat_le _
  have := sum_le_sum this
  simpa [pc] using this

def Z : Pl := ⟨0, 0, 0, 0⟩

theorem cnt_val (x : ℕ) {y : ℕ} (hy : y < 4096) : No9B.val (cntL PSc x Z) y = pc x y := by
  have h0 : No9B.val Z y = 0 := by simp [No9B.val, Z]
  have hs : cntN PSc x y = pc x y := by
    rw [cntN_sum]
    rw [show PSc.length = 12 by simp [PSc]]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.1 hk
    rw [show PSc.getD k 0 = pset 12 k by rw [PSc]; simp [hk'], pset_bit]
    simp [hy, hk']
  have := cntL_val PSc x Z y (by rw [h0, hs]; have := pc_le x y; omega)
  rw [this, h0, hs, zero_add]

theorem pc_msk (S T : Finset (Fin 12)) : pc (msk S) (msk T) = (S ∩ T).card := by
  rw [card_inter_fin]; rfl

theorem msk_univ : msk (univ : Finset (Fin 12)) = 4095 := by decide

theorem pc_full (T : Finset (Fin 12)) : pc 4095 (msk T) = T.card := by
  rw [← msk_univ, pc_msk, univ_inter]

theorem Ws_bit {c : ℕ} (hc : c ≤ 12) {y : ℕ} (hy : y < 4096) :
    (getN WSc c).testBit y = decide (pc 4095 y = c) := by
  have hc' : c < 13 := by omega
  rw [getN_eq, WSc, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc', Option.map_some,
    Option.getD_some, eqS_bit hU _ _ hy, CFc, ← cnt_val 4095 hy]
  rfl

theorem pc9f_eq (x : ℕ) : pc9f x = ∑ i ∈ range 9, (x.testBit i).toNat := by
  have e : ∀ (l : List ℕ) (a : ℕ), l.foldl (fun s i => Nat.add s (Nat.land (Nat.shiftRight x i) 1)) a =
      a + (l.map fun i => (x.testBit i).toNat).sum := by
    intro l; induction l with
    | nil => simp
    | cons i l ih =>
      intro a
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      have : Nat.land (Nat.shiftRight x i) 1 = (x.testBit i).toNat := by
        rw [← tb_eq, tb]
        have h : Nat.land (Nat.shiftRight x i) 1 = (x >>> i) % 2 := Nat.and_one_is_mod _
        rw [h]; rcases Nat.mod_two_eq_zero_or_one (x >>> i) with e | e <;> rw [e] <;> rfl
      rw [this]; show a + _ + _ = _; omega
  rw [pc9f, e, zero_add]
  exact rsum_eq 9 fun i => (x.testBit i).toNat

set_option exponentiation.threshold 5000 in
theorem pc9_all : (List.range 512).all (fun x => Nat.beq (pc9 mkCst x) (pc9f x)) = true := by
  decide +kernel

theorem pc9_tab (x : ℕ) (hx : x < 512) : pc9 mkCst x = pc9f x := by
  have := List.all_eq_true.1 pc9_all x (List.mem_range.2 hx)
  exact Nat.eq_of_beq_eq_true this

theorem pc9_msk (S T : Finset (Fin 9)) : pc9 mkCst (Nat.land (msk S) (msk T)) = (S ∩ T).card := by
  have hl : Nat.land (msk S) (msk T) < 512 := by
    have h1 : Nat.land (msk S) (msk T) ≤ msk S := Nat.and_le_left
    show Nat.land (msk S) (msk T) < 2 ^ 9
    exact lt_of_le_of_lt h1 (msk_lt S)
  rw [pc9_tab _ hl, pc9f_eq, card_inter_fin]
  refine sum_congr rfl fun k _ => ?_
  rw [show Nat.land (msk S) (msk T) = msk S &&& msk T from rfl, Nat.testBit_and]

theorem foldl_bit {α : Type} (y : ℕ) (f : ℕ → α → ℕ) (φ : α → Bool)
    (hf : ∀ s e, (f s e).testBit y = (s.testBit y && φ e)) : ∀ (l : List α) (a : ℕ),
    (l.foldl f a).testBit y = (a.testBit y && l.all φ)
  | [], a => by simp
  | e :: l, a => by rw [List.foldl_cons, foldl_bit y f φ hf l, hf, List.all_cons, Bool.and_assoc]

theorem foldl_add (g : ℕ → ℕ) : ∀ (l : List ℕ) (a : ℕ), l.foldl (fun s i => Nat.add s (g i)) a = a + (l.map g).sum
  | [], a => by simp
  | i :: l, a => by rw [List.foldl_cons, foldl_add g l, List.map_cons, List.sum_cons]; show a + g i + _ = _; omega

end LeapsInBounds.Proofs.BookRamsey4722.No9
