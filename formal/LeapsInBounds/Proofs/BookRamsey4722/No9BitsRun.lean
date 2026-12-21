module

public import LeapsInBounds.Proofs.BookRamsey4722.No9BitsWit

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9

open Finset No9B

theorem ne_zero_of_bit {x y : ℕ} (h : x.testBit y = true) : x ≠ 0 := by
  rintro rfl; simp at h

def hiZ (q : Pl) (y : ℕ) : Prop := q.c0.testBit y = false ∧ q.c1.testBit y = false ∧ q.c2.testBit y = false ∧
  q.c3.testBit y = false

theorem cntL_hi {y : ℕ} : ∀ (ps : List ℕ) (x : ℕ) (q : Pl), (∀ p ∈ ps, p.testBit y = false) → hiZ q y →
    hiZ (cntL ps x q) y
  | [], _, _, _, h => h
  | p :: ps, x, q, hp, h => by
    rw [cntL]
    apply cntL_hi ps _ _ (fun p' h' => hp p' (List.mem_cons_of_mem _ h'))
    cases hb : tb x 0
    · simpa [hb] using h
    · obtain ⟨h0, h1, h2, h3⟩ := h
      have hp0 := hp p (List.mem_cons_self ..)
      simp [hiZ, addPl, h0, h1, h2, h3, hp0]

theorem PSc_hi {y : ℕ} (hy : 4096 ≤ y) : ∀ p ∈ PSc, p.testBit y = false := by
  intro p hp
  simp only [PSc, List.mem_map, List.mem_range] at hp
  obtain ⟨k, -, rfl⟩ := hp
  rw [pset_bit]; simp; omega

theorem geS_hi {q : Pl} {y : ℕ} (hy : 4096 ≤ y) (hq : hiZ q y) (k : ℕ) : (geS UN q k).testBit y = false := by
  have hu : UN.testBit y = false := by rw [U_bit]; simpa using hy
  obtain ⟨h0, h1, h2, h3⟩ := hq
  unfold geS
  cases Nat.ble 16 k
  · simp only [Bool.cond_false]
    cases tb k 0 <;> cases tb k 1 <;> cases tb k 2 <;> cases tb k 3 <;>
      simp [h0, h1, h2, h3, hu]
  · simp

theorem eqS_hi {q : Pl} {y : ℕ} (hy : 4096 ≤ y) (hq : hiZ q y) (k : ℕ) : (eqS UN q k).testBit y = false := by
  show (Nat.land _ _).testBit y = false
  rw [land_bit, geS_hi hy hq, Bool.false_and]

theorem CFc_hi {y : ℕ} (hy : 4096 ≤ y) : hiZ CFc y :=
  cntL_hi PSc 4095 _ (PSc_hi hy) (by simp [hiZ])

theorem WSc_hi {c y : ℕ} (hc : c < 13) (hy : 4096 ≤ y) : (getN WSc c).testBit y = false := by
  rw [getN_eq, WSc, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc, Option.map_some,
    Option.getD_some]
  exact eqS_hi hy (CFc_hi hy) c

variable (W : Wit9)

def bxs (i : ℕ) : List ℕ := (List.range i).map fun r => if h : r < 9 then msk (W.X ⟨r, h⟩) else 0

def bqs (i : ℕ) : List Pl := (bxs W i).map fun x => cntL PSc x Z

def bcnt (i : ℕ) : List ℕ :=
  (List.range 12).map fun w => (univ.filter fun r : Fin 9 => (r : ℕ) < i ∧ ∃ h : w < 12, (⟨w, h⟩ : Fin 12) ∈ W.X r).card

theorem bxs_succ (i : ℕ) (hi : i < 9) : bxs W (i + 1) = bxs W i ++ [msk (W.X ⟨i, hi⟩)] := by
  simp [bxs, List.range_succ, hi]

theorem getN_bxs {i r : ℕ} (hri : r < i) (hr : r < 9) : getN (bxs W i) r = msk (W.X ⟨r, hr⟩) := by
  rw [getN_eq]; simp [bxs, List.getD_eq_getElem?_getD, hri, hr]

theorem bcnt_zero : bcnt W 0 = List.replicate 12 0 := by
  simp [bcnt, List.map_const']

theorem getN_bcnt (i : ℕ) (w : Fin 12) :
    getN (bcnt W i) w = (univ.filter fun r : Fin 9 => (r : ℕ) < i ∧ w ∈ W.X r).card := by
  rw [getN_eq]; simp [bcnt, List.getD_eq_getElem?_getD, w.isLt]

theorem bcnt_succ (i : ℕ) (hi : i < 9) :
    (List.range 12).map (fun w => Nat.add (getN (bcnt W i) w) (cond (tb (msk (W.X ⟨i, hi⟩)) w) 1 0)) =
      bcnt W (i + 1) := by
  refine List.map_congr_left fun w hw => ?_
  obtain ⟨P, rfl⟩ : ∃ P : Fin 12, (P : ℕ) = w := ⟨⟨w, List.mem_range.1 hw⟩, rfl⟩
  rw [getN_bcnt W i P, tb_eq, msk_bit]
  have e : ∀ r : Fin 9, (∃ h : (P : ℕ) < 12, (⟨P, h⟩ : Fin 12) ∈ W.X r) ↔ P ∈ W.X r :=
    fun r => ⟨fun ⟨_, h⟩ => h, fun h => ⟨P.isLt, h⟩⟩
  simp only [e]
  by_cases hm : P ∈ W.X ⟨i, hi⟩
  · have : (univ.filter fun r : Fin 9 => (r : ℕ) < i + 1 ∧ P ∈ W.X r) =
        insert ⟨i, hi⟩ (univ.filter fun r : Fin 9 => (r : ℕ) < i ∧ P ∈ W.X r) := by
      ext r; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases e : (r : ℕ) = i
        · exact Or.inl e
        · exact Or.inr ⟨by omega, h2⟩
      · rintro (e | ⟨h1, h2⟩)
        · refine ⟨by omega, ?_⟩
          have : r = ⟨i, hi⟩ := Fin.ext e
          rw [this]; exact hm
        · exact ⟨by omega, h2⟩
    rw [this, card_insert_of_notMem (by simp)]
    simp [hm]
  · have : (univ.filter fun r : Fin 9 => (r : ℕ) < i + 1 ∧ P ∈ W.X r) =
        (univ.filter fun r : Fin 9 => (r : ℕ) < i ∧ P ∈ W.X r) := by
      ext r; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hc
        have : r = ⟨i, hi⟩ := Fin.ext (show (r : ℕ) = i by omega)
        exact hm (this ▸ h2)
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    rw [this]; simp [hm]

theorem condland_bit (b : Bool) (s g y : ℕ) :
    (cond b (Nat.land s g) s).testBit y = (s.testBit y && (!b || g.testBit y)) := by
  cases b <;> simp

theorem foldl_land_bit {α : Type} (y : ℕ) (g : α → ℕ) (l : List α) (a : ℕ) :
    (l.foldl (fun s e => Nat.land s (g e)) a).testBit y = (a.testBit y && l.all fun e => (g e).testBit y) :=
  foldl_bit y _ _ (fun s e => land_bit s (g e) y) l a

theorem bbeq {a b : Bool} (h : Bool.beq a b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem not_true_of_ne {b : Bool} (h : ¬ b = true) : (!b) = true := by cases b <;> simp_all

theorem foldl_condland_bit {α : Type} (y : ℕ) (b : α → Bool) (g : α → ℕ) (l : List α) (a : ℕ) :
    (l.foldl (fun s e => cond (b e) (Nat.land s (g e)) s) a).testBit y =
      (a.testBit y && l.all fun e => !b e || (g e).testBit y) :=
  foldl_bit y _ _ (fun s e => condland_bit (b e) s (g e) y) l a

theorem candS_bit (C : Cst) (c : ℕ) (Kr Xs : List ℕ) (Qs : List Pl) (cnt : List ℕ) (y : ℕ) :
    (candS C c Kr Xs Qs cnt).testBit y =
      ((getN C.Ws c).testBit y && (List.zip Qs Kr).all (fun qk => (eqS C.U qk.1 qk.2).testBit y) &&
        (List.range 12).all fun w => (!(Nat.ble 4 (getN cnt w)) || (Nat.xor C.U (getN C.Ps w)).testBit y) &&
          (!(!(Nat.beq w 0) && Xs.all (fun x => Bool.beq (tb x (Nat.sub w 1)) (tb x w))) ||
            (Nat.xor C.U (Nat.land (getN C.Ps w) (Nat.xor C.U (getN C.Ps (Nat.sub w 1))))).testBit y)) := by
  unfold candS
  rw [foldl_bit y _ _ (fun s w => by rw [condland_bit, condland_bit, Bool.and_assoc]), foldl_land_bit]

theorem domS_bit (C : Cst) (cms ams Xs : List ℕ) (Qs : List Pl) (w y : ℕ) :
    (domS C cms ams Xs Qs w).testBit y =
      ((getN C.Ws 5).testBit y && (Nat.xor C.U (getN C.Ps w)).testBit y &&
        ((List.range 12).all fun v => !(!(Nat.beq v w) && Nat.ble 4 (pc9 C (Nat.land (getN cms w) (getN cms v)))) ||
          (Nat.xor C.U (getN C.Ps v)).testBit y) &&
        (List.zip (List.zip Xs Qs) ams).all fun e =>
          (leS C.U e.1.2 (Nat.sub (cond (tb e.1.1 w) 3 4) (pc9 C (Nat.land e.2 (getN cms w))))).testBit y) := by
  unfold domS
  simp only [foldl_land_bit, foldl_condland_bit, land_bit]

theorem P_bit {w : ℕ} (hw : w < 12) {y : ℕ} (hy : y < 4096) :
    (Nat.xor mkCst.U (getN mkCst.Ps w)).testBit y = !y.testBit w := by
  rw [mkCst_U, mkCst_Ps, xor_bit, hU y hy, Ps_get hw, pset_bit]; simp [hy, hw]

variable (cs : List ℕ) (Kt : List (List ℕ)) (ams : List ℕ)
  (hcs : ∀ i : Fin 9, getN cs i = (W.X i).card)
  (hKt : ∀ i : Fin 9, (Kt.getD i []).take i =
    (List.range i).map fun r => if h : r < 9 then (W.X i ∩ W.X ⟨r, h⟩).card else 0)
  (hams : ams = (List.range 9).map fun i => if h : i < 9 then msk (W.A ⟨i, h⟩) else 0)
  (hsort : ∀ (i : Fin 9) (w w' : Fin 12), (w' : ℕ) = w + 1 → (∀ r : Fin 9, r < i → (w ∈ W.X r ↔ w' ∈ W.X r)) →
    w' ∈ W.X i → w ∈ W.X i)

include hcs hKt hsort in
theorem cand_mem (i : ℕ) (hi : i < 9) :
    (candS mkCst (getN cs i) ((Kt.getD i []).take i) (bxs W i) (bqs W i) (bcnt W i)).testBit
      (msk (W.X ⟨i, hi⟩)) = true := by
  have hy : msk (W.X ⟨i, hi⟩) < 4096 := msk_lt _
  rw [candS_bit]
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hc : (W.X ⟨i, hi⟩).card ≤ 12 := by simpa using card_le_univ (W.X ⟨i, hi⟩)
    have := hcs ⟨i, hi⟩
    simp only at this
    rw [this, mkCst_Ws, Ws_bit hc hy, pc_full]; simp
  · intro qk hqk
    have h1 := hKt ⟨i, hi⟩
    simp only at h1
    rw [h1, bqs, bxs, List.map_map, List.zip_map', List.mem_map] at hqk
    obtain ⟨r, hr, rfl⟩ := hqk
    have hr9 : r < 9 := by have := List.mem_range.1 hr; omega
    simp only [Function.comp, hr9, ↓reduceDIte]
    rw [mkCst_U, eqS_bit hU _ _ hy, cnt_val _ hy, pc_msk, inter_comm]; simp
  · intro w hw
    have hw' := List.mem_range.1 hw
    obtain ⟨P, rfl⟩ : ∃ P : Fin 12, (P : ℕ) = w := ⟨⟨w, hw'⟩, rfl⟩
    have hmP := msk_bit (W.X ⟨i, hi⟩) P
    refine ⟨?_, ?_⟩
    · rw [P_bit hw' hy, hmP, Bool.or_eq_true]
      by_cases h4 : 4 ≤ getN (bcnt W i) P
      · right
        rw [getN_bcnt] at h4
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        intro hm
        have hsub : insert ⟨i, hi⟩ (univ.filter fun r : Fin 9 => (r : ℕ) < i ∧ P ∈ W.X r) ⊆ W.col P := by
          intro r hr
          rw [mem_insert, mem_filter] at hr
          rw [Wit9.mem_col]
          rcases hr with rfl | ⟨-, -, h⟩
          · exact hm
          · exact h
        have := card_le_card hsub
        rw [card_insert_of_notMem (by simp), show (W.col P).card = 4 from W.hcol P] at this
        omega
      · left; exact not_true_of_ne fun e => h4 (Nat.le_of_ble_eq_true e)
    · by_cases hb : (!(Nat.beq (P : ℕ) 0) && (bxs W i).all fun x => Bool.beq (tb x (Nat.sub P 1)) (tb x P)) = true
      · rw [Bool.or_eq_true]; right
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hb
        obtain ⟨h0, hag⟩ := hb
        have hP0 : (P : ℕ) ≠ 0 := fun e => by rw [e] at h0; simp at h0
        have hp1 : (P : ℕ) - 1 < 12 := by omega
        have hQ := msk_bit (W.X ⟨i, hi⟩) ⟨(P : ℕ) - 1, hp1⟩
        simp only at hQ
        rw [mkCst_U, mkCst_Ps, xor_bit, hU _ hy, land_bit, Ps_get hw', xor_bit, hU _ hy,
          Ps_get (k := Nat.sub P 1) (show (P : ℕ) - 1 < 12 by omega), pset_bit, pset_bit]
        simp only [hw', hp1, decide_true, show Nat.sub (P : ℕ) 1 = (P : ℕ) - 1 from rfl]
        rw [hmP, hQ]
        by_cases hm : P ∈ W.X ⟨i, hi⟩
        · have := hsort ⟨i, hi⟩ ⟨(P : ℕ) - 1, hp1⟩ P (by simp only; omega) (fun r hr => by
            have hr' : (r : ℕ) < i := hr
            have hx := hag (msk (W.X r)) (List.mem_map.2 ⟨r, List.mem_range.2 hr', by simp [r.isLt]⟩)
            rw [tb_eq, tb_eq, show Nat.sub (P : ℕ) 1 = (P : ℕ) - 1 from rfl] at hx
            have e1 := msk_bit (W.X r) ⟨(P : ℕ) - 1, hp1⟩
            have e2 := msk_bit (W.X r) P
            simp only at e1
            rw [e1, e2] at hx
            exact decide_eq_decide.1 (bbeq hx)) hm
          simp [hm, this]
        · simp [hm]
      · rw [Bool.or_eq_true]; left; exact not_true_of_ne hb

set_option exponentiation.threshold 5000 in
theorem cand_lt (i : ℕ) (c : ℕ) (hc : c < 13) (Kr : List ℕ) :
    candS mkCst c Kr (bxs W i) (bqs W i) (bcnt W i) < 2 ^ 4096 :=
  Nat.lt_pow_two_of_testBit _ fun y hy => by
    rw [candS_bit, mkCst_Ws, WSc_hi hc hy]; rfl

theorem bqs_succ (i : ℕ) (hi : i < 9) :
    bqs W i ++ [cntL mkCst.Ps (msk (W.X ⟨i, hi⟩)) ⟨0, 0, 0, 0⟩] = bqs W (i + 1) := by
  rw [bqs, bqs, bxs_succ W i hi, List.map_append]; rfl

include hcs hKt hsort in

theorem rs_true (hst : starsS mkCst ams (bxs W 9) (bqs W 9) = true) :
    ∀ t i, i + t = 9 → rs mkCst cs Kt ams t i (bxs W i) (bqs W i) (bcnt W i) = true
  | 0, i, h => by
    obtain rfl : i = 9 := by omega
    rw [rs]; exact hst
  | t + 1, i, h => by
    have hi : i < 9 := by omega
    have hc : getN cs i < 13 := by
      have e := hcs ⟨i, hi⟩
      have c := card_le_univ (W.X ⟨i, hi⟩)
      rw [Fintype.card_fin] at c
      simp only at e
      omega
    have hlt := cand_lt W i _ hc ((Kt.getD i []).take i)
    rw [rs]
    refine anyL_complete _ 4096 _ hlt hlt _ (cand_mem W cs Kt hcs hKt hsort i hi) ?_
    show rs mkCst cs Kt ams t (i + 1) (bxs W i ++ [msk (W.X ⟨i, hi⟩)])
      (bqs W i ++ [cntL mkCst.Ps (msk (W.X ⟨i, hi⟩)) ⟨0, 0, 0, 0⟩])
      ((List.range 12).map fun w => Nat.add (getN (bcnt W i) w) (cond (tb (msk (W.X ⟨i, hi⟩)) w) 1 0)) = true
    rw [bqs_succ W i hi, bcnt_succ W i hi, ← bxs_succ W i hi]
    exact rs_true hst t (i + 1) (by omega)

end LeapsInBounds.Proofs.BookRamsey4722.No9
