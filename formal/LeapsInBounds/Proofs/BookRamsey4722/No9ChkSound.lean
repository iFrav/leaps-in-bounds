module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Chk
public import LeapsInBounds.Proofs.BookRamsey4722.No9Sort

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9

open Finset No9G

theorem rsum_eq (n : ℕ) (f : ℕ → ℕ) : rsum n f = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp [rsum]
  | succ n ih =>
    simp only [rsum] at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem rsum9 (f : ℕ → ℕ) : rsum 9 f = ∑ k : Fin 9, f k := by
  rw [rsum_eq, Finset.sum_range]

theorem card_inter_sum {n : ℕ} (s t : Finset (Fin n)) :
    (s ∩ t).card = ∑ k, (if k ∈ s then 1 else 0) * (if k ∈ t then 1 else 0) := by
  have e : ∀ k, (if k ∈ s then 1 else 0) * (if k ∈ t then 1 else 0) = if k ∈ s ∩ t then 1 else 0 := by
    intro k; by_cases hs : k ∈ s <;> by_cases ht : k ∈ t <;> simp [hs, ht]
  rw [sum_congr rfl fun k _ => e k, sum_boole, filter_mem_eq_inter, univ_inter]
  simp

theorem range9_split (i : ℕ) (hi : i < 9) :
    List.range 9 = List.range i ++ i :: List.range' (i + 1) (8 - i) := by
  interval_cases i <;> decide

theorem rsum9_split (f : ℕ → ℕ) (i : ℕ) (hi : i < 9) :
    rsum 9 f = rsum i f + f i + ((List.range' (i + 1) (8 - i)).map f).sum := by
  simp only [rsum]
  rw [range9_split i hi, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  ring

section H

variable (W : Wit9) (qL L : List ℕ) (hq : ∀ i, W.q i = ty qL i)
  (hL : ∀ i j : Fin 9, adjL L i j = if j ∈ W.A i then 1 else 0)

include hL in
theorem inter_eq' (i j : Fin 9) : inter L i j = (W.A i ∩ W.A j).card := by
  rw [inter, rsum9, card_inter_sum]
  exact sum_congr rfl fun k _ => by rw [hL, hL]

include hL in
theorem lim_eq (i j : Fin 9) : lim L i j = if j ∈ W.A i then 2 else 3 := by
  rw [lim, hL]
  by_cases h : j ∈ W.A i <;> simp [h]

include hL in
theorem Bv_eq (i j : Fin 9) (hij : i ≠ j) : (Bv L i j : ℤ) = W.B i j := by
  have hb := W.B_nonneg i j hij
  have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  rw [Bv, ite_eq_right hne, lim_eq W L hL, inter_eq' W L hL]
  simp only [Wit9.B] at hb ⊢
  by_cases h : j ∈ W.A i <;> simp only [h, ite_true, ite_false] at hb ⊢ <;> omega

theorem Bv_self (i : ℕ) : Bv L i i = 0 := by simp [Bv]

include hL in
theorem rsumB (i : Fin 9) : ((rsum 9 (Bv L i) : ℕ) : ℤ) = ∑ j, if j = i then 0 else W.B i j := by
  rw [rsum9]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst h; simp [Bv_self]
  · rw [ite_eq_right h]; exact Bv_eq W L hL i j (Ne.symm h)

include hq hL in
theorem delta_eq' (i : Fin 9) : (No9G.delta qL L i : ℤ) = W.delta i := by
  have hn := W.delta_nonneg i
  have hs := rsumB W L hL i
  simp only [Wit9.delta] at hn ⊢
  rw [No9G.delta, cc, ← hq i]
  omega

include hq hL in
theorem hOk_true : hOk qL L = true := by
  simp only [hOk, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq]
  intro i hi
  have hs := rsumB W L hL ⟨i, hi⟩
  have hn := W.delta_nonneg ⟨i, hi⟩
  have hl := W.delta_le ⟨i, hi⟩
  have hd := delta_eq' W qL L hq hL ⟨i, hi⟩
  have hqi : (W.q ⟨i, hi⟩ : ℕ) = ty qL i := hq ⟨i, hi⟩
  simp only [Wit9.delta] at hn hl hd
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : ((3 * cc qL i : ℕ) : ℤ) ≤ rsum 9 (Bv L i) := by
      rw [cc, ← hqi]; push_cast; rw [hs]; omega
    exact_mod_cast this
  · have : ((No9G.delta qL L i + ty qL i : ℕ) : ℤ) ≤ 3 := by
      push_cast; rw [hd, ← hqi]; omega
    exact_mod_cast this
  · intro j hj
    by_cases e : i = j
    · exact Or.inl e
    · right
      have hne : (⟨i, hi⟩ : Fin 9) ≠ ⟨j, hj⟩ := fun h => e (Fin.mk.inj h)
      have hb := W.B_nonneg _ _ hne
      have h1 : inter L i j = _ := inter_eq' W L hL ⟨i, hi⟩ ⟨j, hj⟩
      have h2 : lim L i j = _ := lim_eq W L hL ⟨i, hi⟩ ⟨j, hj⟩
      rw [h1, h2]
      simp only [Wit9.B] at hb
      split_ifs at hb ⊢ <;> omega

end H

theorem vecs_mem : ∀ (js : List ℕ) (cap : ℕ → ℕ) (s : ℕ) (v : ℕ → ℕ), (∀ j ∈ js, v j ≤ cap j) →
    (js.map v).sum = s → js.map v ∈ vecs js cap s
  | [], cap, s, v, _, hs => by simp at hs; subst hs; simp [vecs]
  | j :: js, cap, s, v, hc, hs => by
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    rw [vecs, List.mem_flatMap]
    refine ⟨v j, List.mem_range.2 ?_, List.mem_map.2 ⟨_, vecs_mem js cap (s - v j) v
      (fun x hx => hc x (List.mem_cons_of_mem _ hx)) (by omega), rfl⟩⟩
    have := hc j (List.mem_cons_self ..)
    omega

section D

variable (W : Wit9)

def Dn (i j : ℕ) : ℕ := if h : i < 9 ∧ j < 9 then W.D ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

def vrow (i : ℕ) : List ℕ := (List.range' (i + 1) (8 - i)).map (Dn W i)

def dsW (i : ℕ) : List (List ℕ) := (List.range i).map (vrow W)

theorem Dn_fin (i j : Fin 9) : Dn W i j = W.D i j := by simp [Dn]

theorem Dn_symm (i j : ℕ) : Dn W i j = Dn W j i := by
  unfold Dn
  by_cases h : i < 9 ∧ j < 9
  · simp only [h.1, h.2, and_self, ↓reduceDIte]; exact W.hDsymm _ _
  · have h' : ¬ (j < 9 ∧ i < 9) := fun h' => h ⟨h'.2, h'.1⟩
    simp only [h, h', ↓reduceDIte]

theorem Dn_self (i : ℕ) : Dn W i i = 0 := by
  unfold Dn
  split_ifs with h
  · exact W.hDdiag _
  · rfl

theorem dsW_succ (i : ℕ) : dsW W (i + 1) = dsW W i ++ [vrow W i] := by
  simp [dsW, List.range_succ]

theorem getD_dsW {i r : ℕ} (hr : r < i) : (dsW W i).getD r [] = vrow W r := by
  simp [dsW, List.getD_eq_getElem?_getD, hr]

theorem getD_vrow {r j : ℕ} (hrj : r < j) (hj : j < 9) : (vrow W r).getD (j - r - 1) 0 = Dn W r j := by
  have hlen : j - r - 1 < 8 - r := by omega
  simp only [vrow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range', hlen,
    Option.map_some, Option.getD_some]
  congr 1
  omega

theorem Dlook_dsW {i r j : ℕ} (hri : r < i) (hrj : r < j) (hj : j < 9) : Dlook (dsW W i) r j = Dn W r j := by
  rw [Dlook, ite_eq_left hrj, getD_dsW W hri, getD_vrow W hrj hj]

theorem used_dsW (i : ℕ) (hi : i < 9) : used (dsW W i) i = rsum i (Dn W i) := by
  simp only [used, rsum]
  congr 1
  refine List.map_congr_left fun r hr => ?_
  have hr' := List.mem_range.1 hr
  rw [Dlook_dsW W hr' hr' hi, Dn_symm]

theorem Dlook_full (i j : Fin 9) : Dlook (dsW W 9) i j = W.D i j := by
  rcases lt_trichotomy (i : ℕ) j with h | h | h
  · rw [Dlook_dsW W i.isLt h j.isLt, Dn_fin]
  · have e : i = j := Fin.ext h
    subst e
    simp [Dlook, W.hDdiag]
  · have h' : ¬ (i : ℕ) < j := by omega
    rw [Dlook, ite_eq_right h', ite_eq_left h, getD_dsW W j.isLt, getD_vrow W h i.isLt, Dn_fin, W.hDsymm]

variable (qL L : List ℕ) (hq : ∀ i, W.q i = ty qL i)
  (hL : ∀ i j : Fin 9, adjL L i j = if j ∈ W.A i then 1 else 0)
include hq hL

theorem rowsum_D (i : ℕ) (hi : i < 9) : rsum 9 (Dn W i) = No9G.delta qL L i := by
  have h1 := W.row_D ⟨i, hi⟩
  have h2 := delta_eq' W qL L hq hL ⟨i, hi⟩
  have h3 : ((rsum 9 (Dn W i) : ℕ) : ℤ) = ∑ j, (W.D ⟨i, hi⟩ j : ℤ) := by
    rw [rsum9]; push_cast
    exact sum_congr rfl fun j _ => by have := Dn_fin W ⟨i, hi⟩ j; exact_mod_cast this
  have : ((rsum 9 (Dn W i) : ℕ) : ℤ) = (No9G.delta qL L i : ℤ) := by
    rw [h3, h1, h2]
  exact_mod_cast this

omit hq in
theorem D_le_B (i j : ℕ) (hi : i < 9) (hj : j < 9) (hij : i ≠ j) : Dn W i j ≤ Bv L i j := by
  have hne : (⟨i, hi⟩ : Fin 9) ≠ ⟨j, hj⟩ := fun h => hij (Fin.mk.inj h)
  have h1 := W.inter_eq _ _ hne
  have h2 := Bv_eq W L hL _ _ hne
  have h3 : (Dn W i j : ℤ) = W.D ⟨i, hi⟩ ⟨j, hj⟩ := by
    rw [show Dn W i j = Dn W ((⟨i, hi⟩ : Fin 9) : ℕ) ((⟨j, hj⟩ : Fin 9) : ℕ) from rfl, Dn_fin]
  have : (0 : ℤ) ≤ ((W.X ⟨i, hi⟩ ∩ W.X ⟨j, hj⟩).card : ℤ) := by positivity
  have : (Dn W i j : ℤ) ≤ (Bv L i j : ℤ) := by
    rw [show (Bv L i j : ℤ) = (Bv L ((⟨i, hi⟩ : Fin 9) : ℕ) ((⟨j, hj⟩ : Fin 9) : ℕ) : ℤ) from rfl, h2, h3]
    linarith
  exact_mod_cast this

theorem dExt_mem : ∀ t i : ℕ, i + t ≤ 9 → dsW W (i + t) ∈ dExt qL L (dsW W i) i t
  | 0, i, _ => by simp [dExt]
  | t + 1, i, hit => by
    have hi : i < 9 := by omega
    have hsplit := rsum9_split (Dn W i) i hi
    have hrow := rowsum_D W qL L hq hL i hi
    have hu := used_dsW W i hi
    rw [Dn_self, add_zero] at hsplit
    have hle : used (dsW W i) i ≤ No9G.delta qL L i := by omega
    rw [dExt, ite_eq_left hle, List.mem_flatMap]
    refine ⟨vrow W i, ?_, ?_⟩
    · apply vecs_mem
      · intro j hj
        rw [List.mem_range'_1] at hj
        exact D_le_B W L hL i j hi (by omega) (by omega)
      · omega
    · rw [← dsW_succ, show i + (t + 1) = i + 1 + t by omega]
      exact dExt_mem t (i + 1) (by omega)

theorem dList_complete : dsW W 9 ∈ dList qL L := by
  have := dExt_mem W qL L hq hL 9 0 (by omega)
  simpa [dList, dsW] using this

omit hq in

theorem Kv_eq (i j : Fin 9) (hij : i ≠ j) : Kv L (dsW W 9) i j = (W.X i ∩ W.X j).card := by
  have h1 := W.inter_eq i j hij
  have h2 := Bv_eq W L hL i j hij
  have h3 := Dlook_full W i j
  have : ((Kv L (dsW W 9) i j : ℕ) : ℤ) = ((W.X i ∩ W.X j).card : ℤ) := by
    rw [Kv, h3]
    have hle : W.D i j ≤ Bv L i j := by
      have : (W.D i j : ℤ) ≤ Bv L i j := by
        rw [h2]; have : (0 : ℤ) ≤ ((W.X i ∩ W.X j).card : ℤ) := by positivity
        linarith
      exact_mod_cast this
    push_cast [hle]
    linarith
  exact_mod_cast this

omit hq hL in
theorem triple_card (a b c : Finset (Fin 12)) :
    a.card + b.card + c.card ≤ 12 + (a ∩ b).card + (a ∩ c).card + (b ∩ c).card := by
  have h1 := card_union_add_card_inter a b
  have h2 := card_union_add_card_inter (a ∪ b) c
  have h3 : ((a ∪ b) ∩ c).card ≤ (a ∩ c).card + (b ∩ c).card := by
    rw [union_inter_distrib_right]; exact card_union_le _ _
  have h4 : (a ∪ b ∪ c).card ≤ 12 := by
    have := card_le_univ (a ∪ b ∪ c); simpa using this
  omega

theorem triOk_true : triOk qL L (dsW W 9) = true := by
  simp only [triOk, List.all_eq_true, List.mem_range, List.mem_range'_1, decide_eq_true_eq]
  intro i hi j hj k hk
  have hc : ∀ x : Fin 9, cc qL x = (W.X x).card := fun x => by rw [cc, W.hX, hq]
  have e1 := Kv_eq W L hL ⟨i, hi⟩ ⟨j, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
  have e2 := Kv_eq W L hL ⟨i, hi⟩ ⟨k, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
  have e3 := Kv_eq W L hL ⟨j, by omega⟩ ⟨k, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
  have c1 := hc ⟨i, hi⟩
  have c2 := hc ⟨j, by omega⟩
  have c3 := hc ⟨k, by omega⟩
  simp only at e1 e2 e3 c1 c2 c3
  rw [e1, e2, e3, c1, c2, c3]
  exact triple_card _ _ _

theorem kList_complete : dsW W 9 ∈ kList qL L :=
  List.mem_filter.2 ⟨dList_complete W qL L hq hL, triOk_true W qL L hq hL⟩

end D

end LeapsInBounds.Proofs.BookRamsey4722.No9
