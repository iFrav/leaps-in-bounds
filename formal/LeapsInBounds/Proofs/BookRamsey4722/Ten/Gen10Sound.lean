module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Gen10
public import LeapsInBounds.Proofs.BookRamsey4722.L2
public import Mathlib.Combinatorics.Colex
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10

open Finset

theorem bit_eq (x i : ℕ) : bit x i = if x.testBit i then 1 else 0 := by
  show x >>> i % 2 = _
  rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]

theorem bit_sum (s : Finset ℕ) (k : ℕ) : bit (∑ x ∈ s, 2 ^ x) k = if k ∈ s then 1 else 0 := by
  have h : (∑ x ∈ s, 2 ^ x).testBit k = true ↔ k ∈ s := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, toFinset_bitIndices_sum_two_pow]
  rw [bit_eq]
  by_cases hk : k ∈ s <;> simp [h, hk]

theorem subs_mem : ∀ (js : List ℕ) (k : ℕ) (s : Finset ℕ), (∀ x ∈ s, x ∈ js) → s.card = k →
    ∑ x ∈ s, 2 ^ x ∈ subs js k
  | [], k, s, hs, hk => by
    have e : s = ∅ := eq_empty_of_forall_notMem fun x hx => by simpa using hs x hx
    subst e; subst hk; simp [subs]
  | j :: js, k, s, hs, hk => by
    by_cases hj : j ∈ s
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := card_pos.2 ⟨j, hj⟩; omega⟩
      have h1 : ∀ x ∈ s.erase j, x ∈ js := fun x hx => by
        rcases List.mem_cons.1 (hs x (mem_of_mem_erase hx)) with e | e
        · exact absurd e (ne_of_mem_erase hx)
        · exact e
      have h2 : (s.erase j).card = k' := by rw [card_erase_of_mem hj]; omega
      have ih := subs_mem js k' (s.erase j) h1 h2
      rw [← sum_erase_add s (fun x => 2 ^ x) hj]
      simp only [subs]
      exact List.mem_append_right _ (List.mem_map.2 ⟨_, ih, rfl⟩)
    · have h1 : ∀ x ∈ s, x ∈ js := fun x hx => by
        rcases List.mem_cons.1 (hs x hx) with e | e
        · exact absurd (e ▸ hx) hj
        · exact e
      have ih := subs_mem js k s h1 hk
      cases k with
      | zero => simpa only [subs] using ih
      | succ k => simp only [subs]; exact List.mem_append_left _ ih

theorem cnt_append (A : List ℕ) (x k : ℕ) : cnt (A ++ [x]) k = cnt A k + bit x k := by
  simp [cnt]

section Graph

variable (H : SimpleGraph (Fin 10)) [DecidableRel H.Adj]

def nbr (i : Fin 10) : Finset ℕ := (univ.filter fun j : Fin 10 => i < j ∧ H.Adj i j).map Fin.valEmbedding

def rowMask (i : Fin 10) : ℕ := ∑ x ∈ nbr H i, 2 ^ x

def pre (i : ℕ) : List ℕ := (List.range i).map fun r => if h : r < 10 then rowMask H ⟨r, h⟩ else 0

theorem mem_nbr (i k : Fin 10) : (k : ℕ) ∈ nbr H i ↔ i < k ∧ H.Adj i k := by
  simp only [nbr, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, Fin.val_inj]
  exact ⟨fun ⟨a, h, e⟩ => e ▸ h, fun h => ⟨k, h, rfl⟩⟩

theorem lt_of_mem_nbr {i : Fin 10} {x : ℕ} (hx : x ∈ nbr H i) : (i : ℕ) < x ∧ x < 10 := by
  simp only [nbr, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
  obtain ⟨a, ⟨h1, -⟩, rfl⟩ := hx
  exact ⟨h1, a.isLt⟩

theorem bit_row (i k : Fin 10) : bit (rowMask H i) k = if i < k ∧ H.Adj i k then 1 else 0 := by
  rw [rowMask, bit_sum]
  by_cases h : i < k ∧ H.Adj i k
  · simp [(mem_nbr H i k).2 h, h]
  · simp only [(mem_nbr H i k).not.2 h, h, ite_false]

theorem pre_succ (i : ℕ) (hi : i < 10) : pre H (i + 1) = pre H i ++ [rowMask H ⟨i, hi⟩] := by
  simp [pre, List.range_succ, hi]

theorem cnt_pre (k : Fin 10) : ∀ i : ℕ, i ≤ 10 →
    cnt (pre H i) k = ∑ r : Fin 10, if (r : ℕ) < i then (if r < k ∧ H.Adj r k then 1 else 0) else 0
  | 0, _ => by simp [cnt, pre]
  | i + 1, hi => by
    rw [pre_succ H i (by omega), cnt_append, cnt_pre k i (by omega), bit_row]
    have e : ∀ r : Fin 10, (if (r : ℕ) < i + 1 then (if r < k ∧ H.Adj r k then 1 else 0) else 0) =
        (if (r : ℕ) < i then (if r < k ∧ H.Adj r k then 1 else 0) else 0) +
          (if r = ⟨i, by omega⟩ then (if r < k ∧ H.Adj r k then 1 else 0) else 0) := by
      intro r
      by_cases h2 : r = ⟨i, by omega⟩
      · subst h2; simp
      · have h3 : (r : ℕ) ≠ i := fun e => h2 (Fin.ext e)
        by_cases h1 : (r : ℕ) < i
        · simp [h1, h2, show (r : ℕ) < i + 1 by omega]
        · simp [h1, h2, show ¬ (r : ℕ) < i + 1 by omega]
    rw [sum_congr rfl fun r _ => e r, sum_add_distrib, sum_ite_eq']
    simp

theorem deg_split (i : ℕ) (hi : i < 10) : H.degree ⟨i, hi⟩ =
    (∑ r : Fin 10, if (r : ℕ) < i then (if r < ⟨i, hi⟩ ∧ H.Adj r ⟨i, hi⟩ then 1 else 0) else 0) +
      (nbr H ⟨i, hi⟩).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter,
    nbr, card_map, card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  have hc : H.Adj r ⟨i, hi⟩ ↔ H.Adj ⟨i, hi⟩ r := H.adj_comm _ _
  rcases lt_trichotomy (r : ℕ) i with h | h | h
  · have h1 : r < ⟨i, hi⟩ := Fin.lt_def.2 h
    have h2 : ¬ (⟨i, hi⟩ : Fin 10) < r := fun e => by
      have : i < (r : ℕ) := Fin.lt_def.1 e
      omega
    simp [h, h1, h2, hc]
  · have e : r = ⟨i, hi⟩ := Fin.ext h
    subst e; simp
  · have h1 : ¬ r < ⟨i, hi⟩ := fun e => by
      have : (r : ℕ) < i := Fin.lt_def.1 e
      omega
    have h2 : (⟨i, hi⟩ : Fin 10) < r := Fin.lt_def.2 h
    simp [show ¬ (r : ℕ) < i by omega, h2]

theorem getD_pre (i : Fin 10) : (pre H 10).getD i 0 = rowMask H i := by
  simp [pre, List.getD_eq_getElem?_getD, i.isLt]

theorem adjL_pre (i j : Fin 10) : adjL (pre H 10) i j = if H.Adj i j then 1 else 0 := by
  have hc : H.Adj j i ↔ H.Adj i j := H.adj_comm _ _
  rcases lt_trichotomy i j with h | h | h
  · have h' : (i : ℕ) < j := h
    rw [adjL, ite_eq_left h', getD_pre, bit_row]
    simp [h]
  · subst h; simp [adjL]
  · have h' : (j : ℕ) < i := h
    have h'' : ¬ (i : ℕ) < j := by omega
    rw [adjL, ite_eq_right h'', ite_eq_left h', getD_pre, bit_row]
    simp [h, hc]

variable (qL : List ℕ) (hc : L2.CanonFrom (fun j : Fin 10 => ty qL j) H 0 10)
  (hd : ∀ v : Fin 10, H.degree v + ty qL v = 3)
include hc hd

theorem rowCands_mem (i : ℕ) (hi : i < 10) : rowMask H ⟨i, hi⟩ ∈ rowCands qL (pre H i) i := by
  have hcnt : cnt (pre H i) i = _ := cnt_pre H ⟨i, hi⟩ i hi.le
  have hdeg := deg_split H i hi
  have hdI : H.degree ⟨i, hi⟩ + ty qL i = 3 := hd ⟨i, hi⟩
  have hle : cnt (pre H i) i ≤ 3 - ty qL i := by omega
  rw [rowCands, ite_eq_left hle]
  refine List.mem_filter.2 ⟨?_, ?_⟩
  · show ∑ x ∈ nbr H ⟨i, hi⟩, 2 ^ x ∈ subs (List.range' (i + 1) (9 - i)) _
    apply subs_mem
    · intro x hx
      have h := lt_of_mem_nbr H hx
      have h' : i < x := h.1
      rw [List.mem_range'_1]
      omega
    · omega
  · rw [runOk, List.all_eq_true]
    intro j hj
    rw [List.all_eq_true]
    intro j' hj'
    rw [List.mem_range'_1] at hj hj'
    have hj9 : j < 10 := by omega
    have hj'9 : j' < 10 := by omega
    cases e : (bit (rowMask H ⟨i, hi⟩) j == 1 && ty qL j == ty qL j' && same (pre H i) j j')
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq] at e
      obtain ⟨⟨h1, h2⟩, h3⟩ := e
      have hJ : bit (rowMask H ⟨i, hi⟩) j = _ := bit_row H ⟨i, hi⟩ ⟨j, hj9⟩
      have hJ' : bit (rowMask H ⟨i, hi⟩) j' = _ := bit_row H ⟨i, hi⟩ ⟨j', hj'9⟩
      have hIj : (⟨i, hi⟩ : Fin 10) < ⟨j, hj9⟩ := Fin.mk_lt_mk.2 (by omega)
      have hIj' : (⟨i, hi⟩ : Fin 10) < ⟨j', hj'9⟩ := Fin.mk_lt_mk.2 (by omega)
      have hjj' : (⟨j, hj9⟩ : Fin 10) < ⟨j', hj'9⟩ := Fin.mk_lt_mk.2 (by omega)
      have hadj : H.Adj ⟨i, hi⟩ ⟨j, hj9⟩ := by
        rw [hJ] at h1
        by_contra a
        simp [a] at h1
      have hsame : ∀ r : Fin 10, (r : ℕ) < i → (H.Adj r ⟨j, hj9⟩ ↔ H.Adj r ⟨j', hj'9⟩) := by
        intro r hr
        have hmem : rowMask H r ∈ pre H i :=
          List.mem_map.2 ⟨r, List.mem_range.2 hr, by simp [r.isLt]⟩
        have hb := List.all_eq_true.1 h3 _ hmem
        have hrj : r < (⟨j, hj9⟩ : Fin 10) := Fin.lt_def.2 (show (r : ℕ) < j by omega)
        have hrj' : r < (⟨j', hj'9⟩ : Fin 10) := Fin.lt_def.2 (show (r : ℕ) < j' by omega)
        have b1 : bit (rowMask H r) j = _ := bit_row H r ⟨j, hj9⟩
        have b2 : bit (rowMask H r) j' = _ := bit_row H r ⟨j', hj'9⟩
        rw [beq_iff_eq, b1, b2] at hb
        constructor
        · intro a1; by_contra a2; simp [hrj, hrj', a1, a2] at hb
        · intro a2; by_contra a1; simp [hrj, hrj', a1, a2] at hb
      have hadj' := hc ⟨i, hi⟩ (Nat.zero_le _) hi ⟨j, hj9⟩ ⟨j', hj'9⟩ hIj hjj' ⟨h2, hsame⟩ hadj
      have : bit (rowMask H ⟨i, hi⟩) j' = 1 := by rw [hJ']; simp [hIj', hadj']
      simp [this]

theorem pre_mem : ∀ i : ℕ, i ≤ 10 → pre H i ∈ genL qL i
  | 0, _ => by simp [pre, genL]
  | i + 1, hi => by
    rw [genL, List.mem_flatMap]
    refine ⟨pre H i, pre_mem i (by omega), ?_⟩
    rw [pre_succ H i (by omega)]
    exact List.mem_map.2 ⟨_, rowCands_mem H qL hc hd i (by omega), rfl⟩

theorem pre_ext : ∀ t i : ℕ, i + t ≤ 10 → pre H (i + t) ∈ ext qL (pre H i) i t
  | 0, i, _ => by simp [ext]
  | t + 1, i, hit => by
    rw [ext, List.mem_flatMap]
    refine ⟨rowMask H ⟨i, by omega⟩, rowCands_mem H qL hc hd i (by omega), ?_⟩
    rw [← pre_succ H i (by omega), show i + (t + 1) = i + 1 + t by omega]
    exact pre_ext t (i + 1) (by omega)

theorem chunk_complete (d : ℕ) (hd9 : d ≤ 10) :
    ∃ k < (genL qL d).length, pfx qL d k = pre H d ∧ pre H 10 ∈ ext qL (pfx qL d k) d (10 - d) := by
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem (pre_mem H qL hc hd d hd9)
  refine ⟨k, hk, ?_, ?_⟩
  · simp [pfx, List.getD_eq_getElem?_getD, hk, e]
  · rw [show pfx qL d k = pre H d by simp [pfx, List.getD_eq_getElem?_getD, hk, e]]
    have := pre_ext H qL hc hd (10 - d) d (by omega)
    rwa [show d + (10 - d) = 10 by omega] at this

theorem leaves_complete : pre H 10 ∈ leaves qL := pre_mem H qL hc hd 10 le_rfl

end Graph

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10
