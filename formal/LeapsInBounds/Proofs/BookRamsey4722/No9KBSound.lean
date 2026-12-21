module

public import LeapsInBounds.Proofs.BookRamsey4722.No9KB
public import LeapsInBounds.Proofs.BookRamsey4722.No9BitsStar

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9

open Finset No9G No9B

theorem getL_eq : ∀ (l : List (List ℕ)) (n : ℕ), getL l n = l.getD n []
  | [], _ => by simp [getL]
  | _ :: _, 0 => rfl
  | _ :: as, n + 1 => by simp [getL, getL_eq as n]

theorem bitN_eq (x i : ℕ) : bitN x i = No9G.bit x i := Nat.and_one_is_mod _

theorem ble_dec (a b : ℕ) : Nat.ble a b = decide (a ≤ b) := Bool.eq_iff_iff.2 (by simp [Nat.ble_eq])
theorem blt_dec (a b : ℕ) : Nat.blt a b = decide (a < b) := Bool.eq_iff_iff.2 (by simp [Nat.blt_eq])
theorem beq_dec (a b : ℕ) : Nat.beq a b = decide (a = b) := Bool.eq_iff_iff.2 (by simp [Nat.beq_eq])

theorem adjB_eq (L : List ℕ) (i j : ℕ) : adjB L i j = adjL L i j := by
  simp only [adjB, adjL, blt_dec, Bool.cond_decide, bitN_eq, getN_eq]

theorem interB_eq (L : List ℕ) (i j : ℕ) : interB L i j = inter L i j := by
  rw [interB, foldl_add (fun k => Nat.mul (adjB L i k) (adjB L j k)), zero_add]
  simp only [adjB_eq]; rfl

theorem BvB_eq (L : List ℕ) (i j : ℕ) : BvB L i j = Bv L i j := by
  simp only [BvB, Bv, lim, beq_dec, Bool.cond_decide, adjB_eq, interB_eq, beq_iff_eq, Nat.sub_eq]

theorem BvT_eq (L : List ℕ) {i j : ℕ} (hi : i < 9) (hj : j < 9) : BvT (BT L) i j = Bv L i j := by
  rw [BvT, getN_eq, getL_eq, BT]
  simp [List.getD_eq_getElem?_getD, hi, hj, BvB_eq]

theorem ccB_eq (qL : List ℕ) (i : ℕ) : ccB qL i = cc qL i := by rw [ccB, getN_eq]; rfl

theorem deltaB_eq (qL L : List ℕ) {i : ℕ} (hi : i < 9) : deltaB qL (BT L) i = No9G.delta qL L i := by
  rw [deltaB, foldl_add (BvT (BT L) i), zero_add, ccB_eq, No9G.delta, rsum,
    List.map_congr_left fun j hj => BvT_eq L hi (List.mem_range.1 hj)]
  rfl

theorem vecsB_eq : ∀ (js : List ℕ) (cap cap' : ℕ → ℕ) (s : ℕ), (∀ j ∈ js, cap j = cap' j) →
    vecsB js cap s = vecs js cap' s
  | [], _, _, s, _ => by simp only [vecsB, vecs, beq_dec, Bool.cond_decide]
  | j :: js, cap, cap', s, hc => by
    rw [vecsB, vecs, hc j List.mem_cons_self]
    have e : Nat.add (cond (Nat.ble (cap' j) s) (cap' j) s) 1 = min (cap' j) s + 1 := by
      simp only [ble_dec, Bool.cond_decide, Nat.min_def, Nat.add_eq]
    rw [e]
    congr 1; funext x
    rw [vecsB_eq js cap cap' _ fun j' h' => hc j' (List.mem_cons_of_mem _ h')]
    rfl

theorem DlookB_eq (ds : List (List ℕ)) (i j : ℕ) : DlookB ds i j = Dlook ds i j := by
  simp only [DlookB, Dlook, blt_dec, Bool.cond_decide, getN_eq, getL_eq, Nat.sub_eq]

theorem usedB_eq (ds : List (List ℕ)) (i : ℕ) : usedB ds i = used ds i := by
  rw [usedB, foldl_add (fun r => DlookB ds r i), zero_add]
  simp only [DlookB_eq]; rfl

theorem Dlook_mono (ds : List (List ℕ)) (v : List ℕ) {r j : ℕ} (h : r < j) :
    Dlook ds r j ≤ Dlook (ds ++ [v]) r j := by
  simp only [Dlook, ite_eq_left h]
  by_cases hr : r < ds.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hr]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show ds.length ≤ r by omega)]

theorem used_mono (ds : List (List ℕ)) (v : List ℕ) (j : ℕ) : used ds j ≤ used (ds ++ [v]) j := by
  rw [used, used, rsum_eq, rsum_eq]
  exact Finset.sum_le_sum fun r hr => Dlook_mono ds v (Finset.mem_range.1 hr)

theorem dead_old (qL L : List ℕ) : ∀ (t : ℕ) (ds : List (List ℕ)) (i : ℕ), i + t = 9 → ∀ j, i ≤ j → j < 9 →
    No9G.delta qL L j < used ds j → dExt qL L ds i t = []
  | 0, _, i, h, j, h1, h2, _ => absurd h2 (by omega)
  | t + 1, ds, i, h, j, h1, h2, h3 => by
    rw [dExt]
    by_cases hu : used ds i ≤ No9G.delta qL L i
    · rw [ite_eq_left hu]
      rcases Nat.eq_or_lt_of_le h1 with rfl | hij
      · omega
      · rw [List.flatMap_eq_nil_iff]
        intro v _
        exact dead_old qL L t (ds ++ [v]) (i + 1) (by omega) j (by omega) h2
          (lt_of_lt_of_le h3 (used_mono ds v j))
    · rw [ite_eq_right hu]

theorem dExtB_eq (qL L : List ℕ) : ∀ (t : ℕ) (ds : List (List ℕ)) (i : ℕ), i + t = 9 →
    dExtB qL (BT L) ds i t = dExt qL L ds i t
  | 0, ds, i, _ => by rw [dExtB, dExt]
  | t + 1, ds, i, h => by
    have hi : i < 9 := by omega
    rw [dExtB, dExt]
    cases ho : okAll qL (BT L) ds i
    · rw [Bool.cond_false]
      simp only [okAll, List.all_eq_false, List.mem_range'_1, Nat.sub_eq, ble_dec] at ho
      obtain ⟨j, ⟨hj1, hj2⟩, hj⟩ := ho
      rw [usedB_eq, deltaB_eq qL L (by omega)] at hj
      exact (dead_old qL L (t + 1) ds i h j hj1 (by omega) (Nat.lt_of_not_le (by simpa using hj))).symm
    · rw [Bool.cond_true]
      have hu : used ds i ≤ No9G.delta qL L i := by
        have := List.all_eq_true.1 ho i (by rw [List.mem_range'_1]; simp only [Nat.sub_eq]; omega)
        rw [ble_dec, usedB_eq, deltaB_eq qL L hi] at this
        simpa using this
      rw [usedB_eq, deltaB_eq qL L hi, ite_eq_left hu,
        vecsB_eq _ _ (Bv L i) _ fun j hj => BvT_eq L hi (by rw [List.mem_range'_1] at hj; simp only [Nat.add_eq, Nat.sub_eq] at hj; omega)]
      congr 1; funext v
      exact dExtB_eq qL L t _ (i + 1) (by omega)

theorem all_cg {α : Type} : ∀ (l : List α) (f g : α → Bool), (∀ a ∈ l, f a = g a) → l.all f = l.all g
  | [], _, _, _ => rfl
  | a :: l, f, g, h => by
    rw [List.all_cons, List.all_cons, h a List.mem_cons_self, all_cg l f g fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem KvB_eq (L : List ℕ) (ds : List (List ℕ)) {i j : ℕ} (hi : i < 9) (hj : j < 9) :
    KvB (BT L) ds i j = Kv L ds i j := by
  rw [KvB, BvT_eq L hi hj, DlookB_eq]; rfl

theorem triB_eq (qL L : List ℕ) (ds : List (List ℕ)) : triB qL (BT L) ds = triOk qL L ds := by
  refine all_cg _ _ _ fun i hi => ?_
  have hi' := List.mem_range.1 hi
  refine all_cg _ _ _ fun j hj => ?_
  have hj' : j < 9 := by rw [List.mem_range'_1] at hj; simp only [Nat.add_eq, Nat.sub_eq] at hj; omega
  refine all_cg _ _ _ fun k hk => ?_
  have hk' : k < 9 := by rw [List.mem_range'_1] at hk; simp only [Nat.add_eq, Nat.sub_eq] at hk; omega
  rw [KvB_eq L ds hi' hj', KvB_eq L ds hi' hk', KvB_eq L ds hj' hk', ccB_eq, ccB_eq, ccB_eq, ble_dec]
  rfl

theorem kListB_eq (qL L : List ℕ) : kListB qL L = (kList qL L).map (ktOf (BT L)) := by
  rw [kListB, kList, dList, dExtB_eq qL L 9 [] 0 rfl]
  congr 2; funext ds; exact triB_eq qL L ds

section W

variable (W : Wit9) (qL L : List ℕ) (hq : ∀ i, W.q i = ty qL i)
  (hL : ∀ i j : Fin 9, adjL L i j = if j ∈ W.A i then 1 else 0)

include hL in
theorem ktOf_rows (i : Fin 9) : ((ktOf (BT L) (dsW W 9)).getD i []).take i =
    (List.range i).map fun r => if h : r < 9 then (W.X i ∩ W.X ⟨r, h⟩).card else 0 := by
  have e : (ktOf (BT L) (dsW W 9)).getD i [] = (List.range i).map (KvB (BT L) (dsW W 9) i) := by
    simp [ktOf, List.getD_eq_getElem?_getD, i.isLt]
  rw [e, List.take_of_length_le (by simp)]
  refine List.map_congr_left fun r hr => ?_
  have hr' := List.mem_range.1 hr
  have hr9 : r < 9 := by omega
  simp only [hr9, ↓reduceDIte]
  rw [KvB_eq L _ i.isLt hr9,
    Kv_eq W L hL i ⟨r, hr9⟩ (fun h => by rw [Fin.ext_iff] at h; simp at h; omega)]

include hL in
theorem amsB_eq : amsB L = (List.range 9).map fun i => if h : i < 9 then msk (W.A ⟨i, h⟩) else 0 := by
  refine List.map_congr_left fun i hi => ?_
  obtain ⟨I, rfl⟩ : ∃ I : Fin 9, (I : ℕ) = i := ⟨⟨i, List.mem_range.1 hi⟩, rfl⟩
  simp only [I.isLt, ↓reduceDIte, Fin.eta]
  rw [amB, foldl_add (fun j => Nat.mul (adjB L I j) (Nat.shiftLeft 1 j)), zero_add]
  refine (rsum_eq 9 _).trans ?_
  rw [Finset.sum_range, msk_fin9]
  refine sum_congr rfl fun j _ => ?_
  rw [adjB_eq, hL, sl]
  by_cases h : j ∈ W.A I <;> simp [h]

include hq in
theorem csB_get (i : Fin 9) : getN (csB qL) i = (W.X i).card := by
  rw [csB, getN_map_range _ i.isLt, ccB_eq, cc, W.hX, hq]

variable (hsort : ∀ (i : Fin 9) (w w' : Fin 12), (w' : ℕ) = w + 1 → (∀ r : Fin 9, r < i → (w ∈ W.X r ↔ w' ∈ W.X r)) →
    w' ∈ W.X i → w ∈ W.X i)

include hq hL hsort in

theorem not_deadB (h : deadB qL L = true) : False := by
  have hk : ktOf (BT L) (dsW W 9) ∈ kListB qL L := by
    rw [kListB_eq]; exact List.mem_map_of_mem (kList_complete W qL L hq hL)
  have hr := rs_wit (W := W) (ams := amsB L) (cs := csB qL) (Kt := ktOf (BT L) (dsW W 9))
    (amsB_eq W L hL) (csB_get W qL hq) (ktOf_rows W L hL) hsort
  have := List.all_eq_true.1 h _ hk
  rw [hr] at this
  exact Bool.noConfusion this

end W

end LeapsInBounds.Proofs.BookRamsey4722.No9
