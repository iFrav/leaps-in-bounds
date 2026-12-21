module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsEnc
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsDom
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsK
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsGuardSem
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.AutsOK

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

open LeapsInBounds.Proofs.BookRamsey4722.Ten Finset

set_option linter.concreteInstances false

theorem testBit_mskF {n : ℕ} (S : Finset (Fin n)) (t : ℕ) :
    (mskF S).testBit t = decide (∃ h : t < n, (⟨t, h⟩ : Fin n) ∈ S) := by
  have h := Finset.toFinset_bitIndices_sum_two_pow (S.map Fin.valEmbedding)
  have : (mskF S).testBit t = true ↔ t ∈ S.map Fin.valEmbedding := by
    rw [← Nat.mem_bitIndices, ← List.mem_toFinset, mskF, h]
  apply Bool.eq_iff_iff.2
  rw [this]
  simp only [Finset.mem_map, Fin.valEmbedding_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.isLt, ha⟩
  · rintro ⟨h, ha⟩; exact ⟨_, ha, rfl⟩

theorem testBit_mskF_fin {n : ℕ} (S : Finset (Fin n)) (t : Fin n) : (mskF S).testBit t = decide (t ∈ S) := by
  rw [testBit_mskF]; simp

theorem mskF_lt {n : ℕ} (S : Finset (Fin n)) : mskF S < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun t ht => by
    rw [testBit_mskF]; simp only [decide_eq_false_iff_not, not_exists]; intro h; omega

theorem mskF_and {n : ℕ} (A B : Finset (Fin n)) : mskF A &&& mskF B = mskF (A ∩ B) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, testBit_mskF, testBit_mskF, testBit_mskF]
  by_cases h : t < n
  · simp [h]
  · simp [h]

theorem xor_mskF (A : Finset (Fin 11)) : 2047 ^^^ mskF A = mskF (univ \ A) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_xor, testBit_mskF, testBit_mskF, show (2047 : ℕ) = 2 ^ 11 - 1 by norm_num,
    Nat.testBit_two_pow_sub_one]
  by_cases h : t < 11
  · simp [h]
  · simp [h]

theorem sum_range11 (f : ℕ → ℕ) : ((List.range 11).map f).sum = ∑ t : Fin 11, f t := by
  simp [List.sum_range_succ, Fin.sum_univ_succ]; ring

theorem cnt11_mskF (S : Finset (Fin 11)) : cnt11 (mskF S) = S.card := by
  unfold cnt11
  rw [sum_range11, Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ S)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := univ.filter (· ∉ S)) (fun t ht => by
    simp only [Finset.mem_filter] at ht; simp [testBit_mskF_fin, ht.2]), add_zero]
  exact Finset.sum_congr rfl fun t ht => by simp [testBit_mskF_fin, ht]

theorem cnt11_inter (A B : Finset (Fin 11)) : cnt11 (mskF A &&& mskF B) = (A ∩ B).card := by
  rw [mskF_and, cnt11_mskF]

theorem uOf_false {s : State} {i : ℕ} (h : uOf s i = false) : ∃ hi : i < 10, (⟨i, hi⟩ : Fin 10) ∈ s.P := by
  simpa [uOf] using h

theorem uOf_fin (s : State) (i : Fin 10) : uOf s i = !decide (i ∈ s.P) := by
  simp [uOf]

theorem xOf_fin (s : State) (i : Fin 10) : xOf s i = mskF (s.X i) := by
  simp [xOf]

theorem xOf_lt (s : State) (i : ℕ) : xOf s i < 2048 := by
  unfold xOf; split_ifs
  · exact mskF_lt _
  · norm_num

theorem testBit_xOf (s : State) (i : Fin 10) (w : Fin 11) : (xOf s i).testBit w = decide (w ∈ s.X i) := by
  rw [xOf_fin, testBit_mskF_fin]

variable {adj deg : List ℕ} {LO HI ok8 ok9 ok10 : ℕ} {auts : List (List ℕ)} {cap : ℕ}

theorem tb_high {x k t : ℕ} (h : x < 2 ^ k) (ht : k ≤ t) : x.testBit t = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) ht))

theorem kc_zero {kc : ℕ} {b : ℕ} (hk : kc < 2 ^ 1024)
    (h0 : kc &&& ((2 ^ 1024 - 1) ^^^ b) ≤ 0) (h1 : kc &&& b ≤ 0) : kc = 0 := by
  have e0 := Nat.le_zero.1 h0
  have e1 := Nat.le_zero.1 h1
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.zero_testBit]
  by_cases ht : t < 1024
  · have a0 := congrArg (Nat.testBit · t) e0
    have a1 := congrArg (Nat.testBit · t) e1
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.zero_testBit] at a0 a1
    rw [decide_eq_true ht] at a0
    cases hk : kc.testBit t <;> cases hb : b.testBit t <;> simp only [hk, hb] at a0 a1 ⊢ <;> simp at a0 a1
  · exact tb_high hk (by omega)

theorem masks_none {d : Dat} {Dp K brk r : ℕ} (h : candsOf d Dp K brk r = none) : masksFor d K r = none := by
  unfold candsOf at h
  cases hm : masksFor d K r with
  | none => rfl
  | some p => obtain ⟨m0, m1⟩ := p; rw [hm] at h; exact absurd h (by simp)

theorem cut_of_none {d : Dat} {r b : ℕ} (cw : ColWords d r b) {kc : ℕ → ℕ} (hkc : ∀ w < 11, kc w < 2 ^ 1024)
    (h : masksFor d (pk 1025 11 kc) r = none) : ∃ w < 11, kc w = 0 := by
  rw [masksFor_eq cw hkc] at h
  split_ifs at h with hc
  simp only [not_forall, not_or, not_lt] at hc
  obtain ⟨w, hw, h0, h1⟩ := hc
  exact ⟨w, hw, kc_zero (hkc w hw) h0 h1⟩

theorem close_none {c : ℕ → ℕ} {I : Inst} {tab : Tab} {okm : ℕ}
    (hok : ∀ f ∈ ({8, 9, 10} : Finset ℕ), ∀ M ∈ tab.okmf f, okm.testBit (Tabs.enc M) = true)
    {st : St} {s : State} {r : Fin 10} (hE : EncB LO HI okm c st s)
    (h : candsOf (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) st.Dp st.K st.brk r = none) : NodeDead I tab s := by
  obtain ⟨-, -, -, -, -, -, ⟨kc, hK, hkc, hgood⟩, -, -⟩ := hE
  rw [hK] at h
  obtain ⟨w, hw, hz⟩ := cut_of_none (colWords_mkDat r.isLt) hkc (masks_none h)
  right; left
  refine ⟨⟨w, hw⟩, fun f hf M hM => ?_⟩
  by_contra hne
  have hag : ∀ i ∈ s.P, (i ∈ M ↔ (⟨w, hw⟩ : Fin 11) ∈ s.X i) := fun i hi => by
    by_contra hx; exact hne ⟨i, hi, by tauto⟩
  have := hgood w hw (Tabs.enc M) (Tabs.enc_lt M) (hok f hf M hM) (fun i hi hu => by
    obtain ⟨hi', hP⟩ := uOf_false hu
    have := testBit_xOf s ⟨i, hi'⟩ ⟨w, hw⟩
    have h2 := Tabs.testBit_enc_fin M ⟨i, hi'⟩
    simp only at this h2
    rw [this, h2, decide_eq_decide]; exact hag _ hP)
  rw [hz, Nat.zero_testBit] at this
  exact absurd this (by simp)

theorem uAfter_place (s : State) (r : Fin 10) (x : Finset (Fin 11)) (i : ℕ) :
    uAfter (uOf s) r.val i = uOf (s.place r x) i := by
  unfold uAfter uOf State.place
  by_cases hi : i < 10
  · by_cases hir : i = r.val
    · subst hir; simp
    · have hne : (⟨i, hi⟩ : Fin 10) ≠ r := fun e => hir (by rw [← e])
      simp [hi, hne]; exact fun _ => hir
  · simp [hi]; omega

theorem xAfter_place (s : State) (r : Fin 10) (x : Finset (Fin 11)) (i : ℕ) :
    xAfter (xOf s) r.val (mskF x) i = xOf (s.place r x) i := by
  unfold xAfter xOf State.place
  by_cases hir : i = r.val
  · subst hir; simp
  · simp only [hir, ↓reduceIte]
    by_cases hi : i < 10
    · have hne : (⟨i, hi⟩ : Fin 10) ≠ r := fun e => hir (by rw [← e])
      simp [hi, Function.update_of_ne hne]
    · simp [hi]

theorem uOf_true {s : State} {i : ℕ} (h : uOf s i = true) (hi : i < 10) : (⟨i, hi⟩ : Fin 10) ∉ s.P := by
  intro hm; simp only [uOf] at h; rw [decide_eq_true ⟨hi, hm⟩] at h; exact absurd h (by decide)

theorem uOf_r {s : State} {r : Fin 10} (hr : r ∉ s.P) : uOf s r = true := by
  rw [uOf_fin]; simp [hr]

theorem close_dead {c : ℕ → ℕ} {I : Inst} {tab : Tab} {okm : ℕ}
    (hlo : ∀ i j : Fin 10, tab.lo i j = tab4 LO i j) (hhi : ∀ i j : Fin 10, tab.hi i j = tab4 HI i j)
    (hc : ∀ j : Fin 10, (c j : ℤ) = I.c j) (h14 : ∀ i j : Fin 10, i ≠ j → tab4 HI i j ≤ 14)
    {st : St} {s : State} {r : Fin 10} (hE : EncB LO HI okm c st s) (hr : r ∉ s.P) (x : Finset (Fin 11))
    (hg : guardOK (childSt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) st r (mskF x)) = false) :
    NodeDead I tab (s.place r x) := by
  obtain ⟨hL, hG, -, -, hD, -⟩ := hE
  have hu := uOf_r hr
  have hD' := DpOK_step (adj := adj) (deg := deg) (ok8 := ok8) (ok9 := ok9) (ok10 := ok10) (auts := auts)
    (cap := cap) (x := mskF x) hL hD r.isLt hu (fun j hj hjr => by
      have := h14 r ⟨j, hj⟩ (fun e => hjr (congrArg Fin.val e).symm); simp only at this; omega)
  have hsem := guard_sem (uAfter (uOf s) r) hD'.1 (LOK_step hL r.isLt hu) (GOK_step hG r.isLt hu)
  have hgs : guardOK (childSt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) st r (mskF x)) =
      Nat.beq ((winR (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) r (mskF x) (st.L ^^^ (cU <<< (2049 * r.val)))
        st.Dp + (st.L ^^^ (cU <<< (2049 * r.val)))) &&& (st.G ^^^ (1 <<< (2049 * r.val + 2048))))
        (st.G ^^^ (1 <<< (2049 * r.val + 2048))) := rfl
  rw [hgs] at hg
  have hn : ¬ ∀ j < 10, uAfter (uOf s) r j = true → ∃ y < 2048,
      (winR (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) r (mskF x) (st.L ^^^ (cU <<< (2049 * r.val))) st.Dp).testBit
        (2049 * j + y) = true := fun h => by rw [hsem.2 h] at hg; exact absurd hg (by simp)
  simp only [not_forall, not_exists, not_and] at hn
  obtain ⟨j, hj, huj, hno⟩ := hn
  rw [uAfter_place s r x] at huj
  have hjP : (⟨j, hj⟩ : Fin 10) ∉ (s.place r x).P := by
    exact uOf_true huj hj
  left
  refine ⟨⟨j, hj⟩, hjP, fun y hy => ?_⟩
  by_contra hall
  have hall' : ∀ i ∈ (s.place r x).P, tab.lo i ⟨j, hj⟩ ≤ ((s.place r x).X i ∩ y).card ∧
      ((s.place r x).X i ∩ y).card ≤ tab.hi i ⟨j, hj⟩ := fun i hi => by
    by_contra hb; exact hall ⟨i, hi, hb⟩
  have hcnt : cnt11 (mskF y) = c j := by
    rw [cnt11_mskF]; have := hc ⟨j, hj⟩; simp only at this; omega
  apply absurd (hD'.2 j hj (by rw [uAfter_place s r x]; exact huj) (mskF y) (by have := mskF_lt y; simpa using this)
    hcnt ?_) (hno (mskF y) (by have := mskF_lt y; simpa using this))
  intro i hi hui
  rw [uAfter_place s r x] at hui
  obtain ⟨hi', hP⟩ := uOf_false hui
  rw [xAfter_place s r x, show xOf (s.place r x) i = _ from xOf_fin (s.place r x) ⟨i, hi'⟩, cnt11_inter]
  have := hall' ⟨i, hi'⟩ hP
  rw [hlo, hhi] at this
  exact this

theorem cPAIRS_eq : cPAIRS = pairs.map fun p => (p.1.val, p.2.val) := by decide

theorem pairs_lt : ∀ p ∈ pairs, p.1.val < p.2.val := by decide

theorem bit_Pm {s : State} {Pm : ℕ} (hPm : PmOK (uOf s) Pm) (i : Fin 10) : bit Pm i = decide (i ∈ s.P) := by
  rw [bit_eq, hPm, uOf_fin]; simp

theorem in_get {s : State} {IN : ℕ} (hIN : INB (uOf s) (xOf s) IN) {a b : Fin 10} (hab : a.val < b.val)
    (ha : a ∈ s.P) (hb : b ∈ s.P) : (IN >>> (4 * (10 * a.val + b.val))) &&& 15 = (s.X a ∩ s.X b).card := by
  rw [INB_get hIN hab b.isLt (by rw [uOf_fin]; simp [ha]) (by rw [uOf_fin]; simp [hb]), xOf_fin, xOf_fin,
    cnt11_inter]

def sgFun (sg : List ℕ) : Fin 10 → Fin 10 := fun i => ⟨sg.getD i 0 % 10, Nat.mod_lt _ (by decide)⟩

theorem blt_t {a b : ℕ} (h : a < b) : Nat.blt a b = true := by rw [Nat.blt_eq]; exact h

theorem blt_f {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false :=
  Bool.eq_false_iff.2 fun h' => h (by rwa [Nat.blt_eq] at h')

theorem lex_of_autOk (d : Dat) {s : State} {IN Pm : ℕ} (hIN : INB (uOf s) (xOf s) IN) (hPm : PmOK (uOf s) Pm)
    {sg : List ℕ} (hb : ∀ i < 10, sg.getD i 0 < 10) (hinj : ∀ i < 10, ∀ j < 10, sg.getD i 0 = sg.getD j 0 → i = j) :
    ∀ ps : List (Fin 10 × Fin 10), (∀ p ∈ ps, p.1.val < p.2.val) →
      autOk d IN Pm sg (ps.map fun p => (p.1.val, p.2.val)) = false →
      lexBelow (ps.map fun p => (inter s p, inter s (sgFun sg p.1, sgFun sg p.2))) = true := by
  intro ps
  induction ps with
  | nil => intro _ h; simp [autOk] at h
  | cons p ps ih =>
    intro hlt h
    obtain ⟨i, j⟩ := p
    have hij : i.val < j.val := hlt _ (List.mem_cons_self ..)
    have hsi := hb i i.isLt
    have hsj := hb j j.isLt
    have hne : sg.getD i 0 ≠ sg.getD j 0 := fun e => by have := hinj i i.isLt j j.isLt e; omega
    have eσi : sgFun sg i = ⟨sg.getD i 0, hsi⟩ := Fin.ext (Nat.mod_eq_of_lt hsi)
    have eσj : sgFun sg j = ⟨sg.getD j 0, hsj⟩ := Fin.ext (Nat.mod_eq_of_lt hsj)
    have bi := bit_Pm hPm i
    have bj := bit_Pm hPm j
    have bsi := bit_Pm hPm ⟨sg.getD i 0, hsi⟩
    have bsj := bit_Pm hPm ⟨sg.getD j 0, hsj⟩
    simp only at bsi bsj
    simp only [List.map_cons, autOk] at h
    rw [bi, bj, bsi, bsj] at h
    simp only [List.map_cons]
    by_cases hall : i ∈ s.P ∧ j ∈ s.P ∧ (⟨sg.getD i 0, hsi⟩ : Fin 10) ∈ s.P ∧ (⟨sg.getD j 0, hsj⟩ : Fin 10) ∈ s.P
    · obtain ⟨h1, h2, h3, h4⟩ := hall
      have hv := in_get hIN hij h1 h2
      have hw : (IN >>> (4 * (10 * (bif Nat.blt (sg.getD i 0) (sg.getD j 0) then sg.getD i 0 else sg.getD j 0) +
          (bif Nat.blt (sg.getD i 0) (sg.getD j 0) then sg.getD j 0 else sg.getD i 0)))) &&& 15 =
          (s.X ⟨sg.getD i 0, hsi⟩ ∩ s.X ⟨sg.getD j 0, hsj⟩).card := by
        by_cases hlt' : sg.getD i 0 < sg.getD j 0
        · have : Nat.blt (sg.getD i 0) (sg.getD j 0) = true := blt_t hlt'
          rw [this]; exact in_get hIN (a := ⟨_, hsi⟩) (b := ⟨_, hsj⟩) hlt' h3 h4
        · have : Nat.blt (sg.getD i 0) (sg.getD j 0) = false := blt_f hlt'
          rw [this, Finset.inter_comm]
          exact in_get hIN (a := ⟨_, hsj⟩) (b := ⟨_, hsi⟩) (by simp only; omega) h4 h3
      simp only [h1, h2, h3, h4, decide_true, Bool.and_self, Bool.not_true, Tabs.nadd, Tabs.nmul,
        Tabs.nshr, Tabs.nland] at h
      have ei : inter s (i, j) = some (s.X i ∩ s.X j).card := by
        unfold inter; simp only [h1, h2, and_self, ↓reduceIte]
      have es : inter s (sgFun sg i, sgFun sg j) =
          some (s.X ⟨sg.getD i 0, hsi⟩ ∩ s.X ⟨sg.getD j 0, hsj⟩).card := by
        unfold inter; rw [eσi, eσj]; simp only [h3, h4, and_self, ↓reduceIte]
      rw [ei, es]
      rw [hv, hw] at h
      simp only [Bool.cond_false] at h
      by_cases hA : (s.X i ∩ s.X j).card < (s.X ⟨sg.getD i 0, hsi⟩ ∩ s.X ⟨sg.getD j 0, hsj⟩).card
      · simp only [lexBelow, hA, ↓reduceIte]
      · by_cases hB : (s.X ⟨sg.getD i 0, hsi⟩ ∩ s.X ⟨sg.getD j 0, hsj⟩).card < (s.X i ∩ s.X j).card
        · have : Nat.blt (s.X ⟨sg.getD i 0, hsi⟩ ∩ s.X ⟨sg.getD j 0, hsj⟩).card (s.X i ∩ s.X j).card = true :=
            blt_t hB
          rw [this] at h; exact absurd h (by simp)
        · have heq : (s.X i ∩ s.X j).card = (s.X ⟨sg.getD i 0, hsi⟩ ∩ s.X ⟨sg.getD j 0, hsj⟩).card := by omega
          have e1 : Nat.blt (s.X ⟨sg.getD i 0, hsi⟩ ∩ s.X ⟨sg.getD j 0, hsj⟩).card (s.X i ∩ s.X j).card = false :=
            blt_f hB
          have e2 : Nat.blt (s.X i ∩ s.X j).card (s.X ⟨sg.getD i 0, hsi⟩ ∩ s.X ⟨sg.getD j 0, hsj⟩).card = false :=
            blt_f hA
          rw [e1, e2] at h
          simp only [Bool.cond_false] at h
          simp only [lexBelow, heq, lt_self_iff_false, ↓reduceIte]
          exact ih (fun p hp => hlt p (List.mem_cons_of_mem _ hp)) h
    · have : (decide (i ∈ s.P) && decide (j ∈ s.P) && decide ((⟨sg.getD i 0, hsi⟩ : Fin 10) ∈ s.P) &&
          decide ((⟨sg.getD j 0, hsj⟩ : Fin 10) ∈ s.P)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
      rw [this] at h; exact absurd h (by simp)

theorem symOk_false {d : Dat} {IN Pm : ℕ} : ∀ gs : List (List ℕ), symOk d IN Pm gs = false →
    ∃ sg ∈ gs, autOk d IN Pm sg d.PAIRS = false
  | [], h => by simp [symOk] at h
  | sg :: gs, h => by
    simp only [symOk, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · exact ⟨sg, List.mem_cons_self .., h⟩
    · obtain ⟨g, hg, h'⟩ := symOk_false gs h; exact ⟨g, List.mem_cons_of_mem _ hg, h'⟩

theorem close_lex {c : ℕ → ℕ} {okm : ℕ}
    (hb : ∀ sg ∈ auts, ∀ i < 10, sg.getD i 0 < 10)
    (hinj : ∀ sg ∈ auts, ∀ i < 10, ∀ j < 10, sg.getD i 0 = sg.getD j 0 → i = j)
    {st : St} {s : State} {r : Fin 10} (hE : EncB LO HI okm c st s) (hr : r ∉ s.P) (x : Finset (Fin 11))
    (hs : symOk (mkDat adj deg LO HI ok8 ok9 ok10 auts cap)
      (childSt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) st r (mskF x)).IN
      (childSt (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) st r (mskF x)).Pm
      (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).AUTS = false) :
    ∃ σ ∈ Tabs.autsOf auts, LexBelow (s.place r x) σ := by
  obtain ⟨-, -, hPm, hXP, -, -, -, hIN, -⟩ := hE
  have hu := uOf_r hr
  have hIN' := INB_step (adj := adj) (deg := deg) (LO := LO) (HI := HI) (ok8 := ok8) (ok9 := ok9)
    (ok10 := ok10) (auts := auts) (cap := cap) hIN hXP hPm r.isLt hu (by have := mskF_lt x; simpa using this)
    (xOf_lt s)
  have hPm' := PmOK_step hPm r.isLt
  rw [show uAfter (uOf s) r = uOf (s.place r x) from funext (uAfter_place s r x)] at hIN' hPm'
  rw [show xAfter (xOf s) r (mskF x) = xOf (s.place r x) from funext (xAfter_place s r x)] at hIN'
  obtain ⟨sg, hsg, h⟩ := symOk_false _ hs
  refine ⟨sgFun sg, List.mem_map.2 ⟨sg, hsg, rfl⟩, ?_⟩
  have hP : (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).PAIRS = pairs.map fun p => (p.1.val, p.2.val) := cPAIRS_eq
  rw [hP] at h
  exact lex_of_autOk _ hIN' hPm' (hb sg hsg) (hinj sg hsg) pairs pairs_lt h

def rcut (d : Dat) (t colw i x : ℕ) : ℕ :=
  let a := (d.ADJ >>> (10 * i)) &&& 1023
  let di := (d.DEG >>> (4 * i)) &&& 15
  let p := popT d (colw &&& a)
  bif bit colw i then (bif Nat.ble p 3 then rng d.U (cnt d x) 0 (3 - p) else 0)
  else ge d.U (cnt d (d.FULL ^^^ x)) (d.KB + p - di - t)

theorem rowCut_bit (d : Dat) (t colw y : ℕ) : ∀ (Xs : List ℕ) (i acc : ℕ), acc.testBit y = true →
    (∀ k < Xs.length, (rcut d t colw (i + k) (Xs.getD k 0)).testBit y = true) →
    (rowCut d t colw i (Xs.map (cnt d)) (Xs.map fun x => cnt d (d.FULL ^^^ x)) acc).testBit y = true
  | [], i, acc, h, _ => by simpa [rowCut] using h
  | x :: Xs, i, acc, h, hk => by
    have h0 : Nat.beq acc 0 = false := by
      exact Bool.eq_false_iff.2 fun h' => by rw [Nat.eq_of_beq_eq_true h'] at h; simp at h
    simp only [List.map_cons, rowCut, h0, Bool.cond_false, Tabs.nland]
    apply rowCut_bit d t colw y Xs (i + 1)
    · rw [Nat.testBit_and, h, Bool.true_and]
      have := hk 0 (by simp)
      simpa [rcut] using this
    · intro k hk'
      have := hk (k + 1) (by simp; omega)
      rw [show i + 1 + k = i + (k + 1) by omega]
      simpa using this

theorem rowsOf_length : ∀ n XP, (rowsOf n XP).length = n
  | 0, _ => rfl
  | n + 1, XP => by simp [rowsOf, rowsOf_length n]

theorem rowsOf_getD : ∀ n XP k, k < n → (rowsOf n XP).getD k 0 = (XP >>> (11 * k)) &&& 2047
  | 0, _, _, h => absurd h (by omega)
  | n + 1, XP, 0, _ => by simp [rowsOf]
  | n + 1, XP, k + 1, h => by
    simp only [rowsOf, List.getD_cons_succ]
    rw [rowsOf_getD n _ k (by omega), Tabs.nshr, ← Nat.shiftRight_add]
    congr 2; ring

theorem wLoop_true (d : Dat) (C : ℕ) (qxs qcs : List Pl) : ∀ (Ps : List ℕ) (w : ℕ), wLoop d C qxs qcs w Ps = true →
    ∃ k < Ps.length, rowCut d (popT d ((C >>> (10 * (w + k))) &&& 1023)) ((C >>> (10 * (w + k))) &&& 1023) 0 qxs qcs
      ((baseF d (popT d ((C >>> (10 * (w + k))) &&& 1023)) ((C >>> (10 * (w + k))) &&& 1023) 8 |||
        baseF d (popT d ((C >>> (10 * (w + k))) &&& 1023)) ((C >>> (10 * (w + k))) &&& 1023) 9 |||
        baseF d (popT d ((C >>> (10 * (w + k))) &&& 1023)) ((C >>> (10 * (w + k))) &&& 1023) 10) &&&
        (d.U ^^^ getL Ps k)) = 0
  | [], _, h => by simp [wLoop] at h
  | P :: Ps, w, h => by
    simp only [wLoop, Tabs.nshr, Tabs.nmul, Tabs.nland, Tabs.nlor, Tabs.nxor] at h
    rw [Bool.cond_eq_ite] at h
    split_ifs at h with hb
    · exact ⟨0, by simp, by simpa [getL] using Nat.eq_of_beq_eq_true hb⟩
    · obtain ⟨k, hk, h'⟩ := wLoop_true d C qxs qcs Ps (w + 1) h
      exact ⟨k + 1, by simp; omega, by rw [show w + (k + 1) = w + 1 + k by omega]; simpa [getL] using h'⟩

theorem ble_t {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := by rw [Nat.ble_eq]; exact h

theorem enc_inter (A B : Finset (Fin 10)) : Tabs.enc A &&& Tabs.enc B = Tabs.enc (A ∩ B) := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, Tabs.testBit_enc, Tabs.testBit_enc, Tabs.testBit_enc]
  by_cases h : t < 10
  · simp [h]
  · simp [h]

theorem sdiff_card (A B : Finset (Fin 11)) : ((univ \ A) ∩ B).card = (B \ A).card := by
  congr 1; ext v; simp [and_comm]

theorem close_full {c : ℕ → ℕ} {I : Inst} {tab : Tab} {okm : ℕ}
    (hadj : ∀ i : Fin 10, (packL 10 adj >>> (10 * i.val)) &&& 1023 = Tabs.enc (I.H i))
    (hdeg : ∀ i : Fin 10, (packL 4 deg >>> (4 * i.val)) &&& 15 = I.d i)
    (hokf : ∀ f M, M ∈ tab.okmf f → (Tabs.okOf ok8 ok9 ok10 f).testBit (Tabs.enc M) = true)
    {st : St} {s : State} (hE : EncB LO HI okm c st s) (hP : s.P = univ)
    (h : fullOK (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) st = true) : SClosed I s (D0 I tab s) := by
  obtain ⟨-, -, -, hXP, -, -, -, -, hC⟩ := hE
  have hall : ∀ i : Fin 10, i ∈ s.P := fun i => by rw [hP]; exact Finset.mem_univ i
  obtain ⟨k, hk, hz⟩ := wLoop_true _ _ _ _ _ 0 h
  have hPS : (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).PS = cPS := rfl
  have hUU : (mkDat adj deg LO HI ok8 ok9 ok10 auts cap).U = cU := rfl
  rw [hPS, hUU] at hz
  have hk11 : k < 11 := by rw [hPS, cPS_length] at hk; exact hk
  simp only [Nat.zero_add] at hz
  set w : Fin 11 := ⟨k, hk11⟩
  refine SClosed.empty _ w (Finset.eq_empty_of_forall_notMem fun Y hY => ?_)
  simp only [D0, Finset.mem_filter, Finset.mem_univ, true_and] at hY
  obtain ⟨hwY, h4, h8, h10, hMok, hrow⟩ := hY

  have hcol : (st.C >>> (10 * k)) &&& 1023 = Tabs.enc (s.col w) := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_and, Nat.testBit_shiftRight, show (1023 : ℕ) = 2 ^ 10 - 1 by norm_num,
      Nat.testBit_two_pow_sub_one, Tabs.testBit_enc]
    by_cases ht : t < 10
    · rw [hC]
      have e1 : (10 * k + t) % 10 = t := by omega
      have e2 : (10 * k + t) / 10 = k := by omega
      rw [e1, e2, uOf_fin s ⟨t, ht⟩, testBit_xOf s ⟨t, ht⟩ w]
      simp [ht, hall, State.col, show 10 * k + t < 110 by omega, w]
    · simp [ht]
  set M := s.col w with hMdef
  have hy : mskF Y < 2048 := by have := mskF_lt Y; simpa using this
  have hpopc : popT (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) (Tabs.enc M) = M.card := Tabs.pc_enc M
  rw [hcol, hpopc] at hz

  have hU : cU.testBit (mskF Y) = true := by rw [cU_testBit]; simpa using hy
  have hbase : ((baseF (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) M.card (Tabs.enc M) 8 |||
      baseF (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) M.card (Tabs.enc M) 9 |||
      baseF (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) M.card (Tabs.enc M) 10) &&&
      (cU ^^^ getL cPS k)).testBit (mskF Y) = true := by
    have hok := hokf _ M hMok
    have hYc : pv cPC (mskF Y) = Y.card := by rw [cPC_pv hy, pc11_eq hy, cnt11_mskF]
    have he := Tabs.enc_lt M
    have hb : ∀ f, f = M.card + Y.card →
        (baseF (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) M.card (Tabs.enc M) f).testBit (mskF Y) = true := by
      rintro f rfl
      have hOKF : bit (ok8 ||| (ok9 <<< 1024) ||| (ok10 <<< 2048)) (1024 * (M.card + Y.card - 8) + Tabs.enc M) = true := by
        rw [bit_eq]
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
        unfold Tabs.okOf at hok
        by_cases f8 : M.card + Y.card = 8
        · rw [ite_eq_left_of_eq_true _ _ (eq_true f8)] at hok; rw [f8]; simp [hok]
        · by_cases f9 : M.card + Y.card = 9
          · rw [ite_eq_right_of_eq_false _ _ (eq_false f8), ite_eq_left_of_eq_true _ _ (eq_true f9)] at hok; rw [f9]
            simp only [show 1024 * (9 - 8) + Tabs.enc M = 1024 + Tabs.enc M by omega]
            simp [hok]
          · have f10 : M.card + Y.card = 10 := by omega
            rw [ite_eq_right_of_eq_false _ _ (eq_false f8), ite_eq_right_of_eq_false _ _ (eq_false f9),
              ite_eq_left_of_eq_true _ _ (eq_true f10)] at hok; rw [f10]
            simp only [show 1024 * (10 - 8) + Tabs.enc M = 2048 + Tabs.enc M by omega]
            simp [hok]
      show (bif Nat.ble M.card (M.card + Y.card) && Nat.ble (4 + M.card) (M.card + Y.card) &&
          Nat.ble (M.card + Y.card - M.card) 10 &&
          bit (ok8 ||| (ok9 <<< 1024) ||| (ok10 <<< 2048)) (1024 * (M.card + Y.card - 8) + Tabs.enc M)
        then rng cU cPC (M.card + Y.card - M.card) (M.card + Y.card - M.card) else 0).testBit (mskF Y) = true
      rw [hOKF]
      have e1 : Nat.ble M.card (M.card + Y.card) = true := ble_t (by omega)
      have e2 : Nat.ble (4 + M.card) (M.card + Y.card) = true := ble_t (by omega)
      have e3 : Nat.ble (M.card + Y.card - M.card) 10 = true := ble_t (by omega)
      rw [e1, e2, e3]
      simp only [Bool.and_self, Bool.cond_true]
      rw [testBit_rng _ _ _ _ _ hU, hYc]
      simp
    rw [Nat.testBit_and, Nat.testBit_xor, hU, cPS_testBit hk11 hy, testBit_mskF_fin Y w]
    simp only [hwY, decide_false, Bool.not_false, Bool.and_true, Bool.true_xor]
    simp only [Nat.testBit_or]
    by_cases f8 : M.card + Y.card = 8
    · simp [hb 8 f8.symm]
    · by_cases f9 : M.card + Y.card = 9
      · simp [hb 9 f9.symm]
      · simp [hb 10 (by omega)]

  have hrc := rowCut_bit (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) M.card (Tabs.enc M) (mskF Y) (rowsOf 10 st.XP) 0 _
    hbase (fun i hi => by
      rw [rowsOf_length] at hi
      rw [rowsOf_getD 10 st.XP i hi, Nat.zero_add]
      have hX := row_of_XP hXP hi (by rw [uOf_fin s ⟨i, hi⟩]; simp [hall]) (xOf_lt s i)
      rw [hX, xOf_fin s ⟨i, hi⟩]
      have hrowi := hrow ⟨i, hi⟩
      have ha : (packL 10 adj >>> (10 * i)) &&& 1023 = Tabs.enc (I.H ⟨i, hi⟩) := hadj ⟨i, hi⟩
      have hd : (packL 4 deg >>> (4 * i)) &&& 15 = I.d ⟨i, hi⟩ := hdeg ⟨i, hi⟩
      have hp : popT (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) (Tabs.enc M &&& Tabs.enc (I.H ⟨i, hi⟩)) =
          (M ∩ I.H ⟨i, hi⟩).card := by rw [enc_inter]; exact Tabs.pc_enc _
      have hbit : bit (Tabs.enc M) i = decide ((⟨i, hi⟩ : Fin 10) ∈ M) := by
        rw [bit_eq]; exact Tabs.testBit_enc_fin M ⟨i, hi⟩
      show (bif bit (Tabs.enc M) i then
          (bif Nat.ble (popT (mkDat adj deg LO HI ok8 ok9 ok10 auts cap)
              (Tabs.enc M &&& ((packL 10 adj >>> (10 * i)) &&& 1023))) 3 then
            rng cU (cntL cPS (mskF (s.X ⟨i, hi⟩)) ⟨0, 0, 0, 0⟩) 0
              (3 - popT (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) (Tabs.enc M &&& ((packL 10 adj >>> (10 * i)) &&& 1023)))
            else 0)
          else ge cU (cntL cPS (2047 ^^^ mskF (s.X ⟨i, hi⟩)) ⟨0, 0, 0, 0⟩)
            (14 + popT (mkDat adj deg LO HI ok8 ok9 ok10 auts cap) (Tabs.enc M &&& ((packL 10 adj >>> (10 * i)) &&& 1023)) -
              ((packL 4 deg >>> (4 * i)) &&& 15) - M.card)).testBit (mskF Y) = true
      rw [ha, hd, hp, hbit]
      by_cases hm : (⟨i, hi⟩ : Fin 10) ∈ M
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)] at hrowi
        have hc3 : (M ∩ I.H ⟨i, hi⟩).card ≤ 3 := by omega
        rw [decide_eq_true hm, Bool.cond_true, show Nat.ble (M ∩ I.H ⟨i, hi⟩).card 3 = true from ble_t hc3,
          Bool.cond_true, testBit_rng _ _ _ _ _ hU, pv_cnt_PS hy, Nat.land_comm, cnt11_inter]
        simp only [decide_eq_true_eq]
        omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)] at hrowi
        rw [decide_eq_false hm, Bool.cond_false, testBit_ge _ _ _ _ hU, pv_cnt_PS hy, xor_mskF, cnt11_inter,
          sdiff_card]
        simp only [decide_eq_true_eq]
        omega)
  rw [hz] at hrc
  simp at hrc

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
