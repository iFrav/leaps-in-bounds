module

public import LeapsInBounds.Proofs.BookRamsey4722.L2
public import LeapsInBounds.Proofs.BookRamsey4722.Gen
public import LeapsInBounds.Proofs.BookRamsey4722.LocalH

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Gen

open Finset LeapsInBounds.Proofs.BookRamsey4722.L2

theorem fldN_eq_div (x v : ℕ) : fldN x v = x / 16 ^ v % 16 := by
  unfold fldN; rw [Nat.shiftRight_eq_div_pow, pow_mul]; norm_num

theorem fldN_sub_pow (R p : ℕ) (hp : 0 < fldN R p) (v : ℕ) :
    fldN (R - (1 <<< (4 * p))) v = fldN R v - (if v = p then 1 else 0) := by
  rw [Nat.one_shiftLeft, pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num, fldN_eq_div, fldN_eq_div]
  rw [fldN_eq_div] at hp
  have hRP : 16 ^ p ≤ R := by
    by_contra h; rw [Nat.div_eq_of_lt (not_le.1 h)] at hp; simp at hp
  rcases lt_trichotomy v p with hv | rfl | hv
  · simp only [hv.ne, ↓reduceIte, Nat.sub_zero]
    obtain ⟨k, hk⟩ : ∃ k, p = v + 1 + k := ⟨p - v - 1, by omega⟩
    have hQ : 16 ^ p = 16 ^ v * (16 * 16 ^ k) := by rw [hk, pow_add, pow_add, pow_one]; ring
    rw [hQ, Nat.sub_mul_div]
    have : 16 * 16 ^ k ≤ R / 16 ^ v := by
      rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]; rwa [hQ] at hRP
    generalize R / 16 ^ v = x at *
    generalize 16 ^ k = K at *
    omega
  · simp only [↓reduceIte]
    rw [show R - 16 ^ v = R - 16 ^ v * 1 by rw [mul_one], Nat.sub_mul_div]
    generalize R / 16 ^ v = x at *
    omega
  · simp only [hv.ne', ↓reduceIte, Nat.sub_zero]
    obtain ⟨k, hk⟩ : ∃ k, v = p + 1 + k := ⟨v - p - 1, by omega⟩
    have hQ : 16 ^ v = 16 ^ p * (16 * 16 ^ k) := by rw [hk, pow_add, pow_add, pow_one]; ring
    have h2 : R % 16 ^ v / 16 ^ p % 16 = R / 16 ^ p % 16 := by
      rw [hQ, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_mul_right 16 _)]
    have hmod : 16 ^ p ≤ R % 16 ^ v := by
      by_contra h; rw [Nat.div_eq_of_lt (not_le.1 h)] at h2
      generalize R / 16 ^ p = y at *
      omega
    have hR := Nat.div_add_mod R (16 ^ v)
    have hlt := Nat.mod_lt R (show 0 < 16 ^ v by positivity)
    have hsplit : R - 16 ^ p = 16 ^ v * (R / 16 ^ v) + (R % 16 ^ v - 16 ^ p) := by
      generalize 16 ^ v * (R / 16 ^ v) = M at *
      omega
    have hsmall : (R % 16 ^ v - 16 ^ p) / 16 ^ v = 0 := Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hlt)
    rw [hsplit, Nat.mul_add_div (by positivity), hsmall, Nat.add_zero]

theorem testBit_or_pow (A a b n : ℕ) :
    (A ||| (1 <<< a) ||| (1 <<< b)).testBit n = (A.testBit n || decide (a = n) || decide (b = n)) := by
  simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]

theorem testBit_key (A v i r : ℕ) (hr : r < i) (hi : i ≤ 10) :
    (row A v % (1 <<< i)).testBit r = A.testBit (16 * v + r) := by
  unfold row
  rw [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, show (1024 : ℕ) = 2 ^ 10 by norm_num, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  simp [hr, show r < 10 by omega]

theorem rowDFS_path (dP hP i : ℕ) (fin : ℕ → ℕ → ℕ → ℕ → ℕ) (inX : ℕ → Prop) (Inv : ℕ → ℕ → ℕ → ℕ → Prop)
    (hle : ∀ m left A R, Inv m left A R → left ≤ m)
    (hin : ∀ m left A R, Inv (m + 1) left A R → inX (i + m + 1) →
      0 < left ∧ 0 < fldN R (i + m + 1) ∧ closedOk dP hP i A (i + m + 1) = true ∧
      Inv m (left - 1) (A ||| (1 <<< (16 * i + (i + m + 1))) ||| (1 <<< (16 * (i + m + 1) + i)))
        (R - (1 <<< (4 * (i + m + 1)))))
    (hout : ∀ m left A R, Inv (m + 1) left A R → ¬ inX (i + m + 1) → Inv m left A R) :
    ∀ m left A R s, Inv m left A R → rowDFS dP hP i fin m left A R s % 2 = 1 →
      ∃ A' R' s', Inv 0 0 A' R' ∧ fin 0 A' R' s' % 2 = 1 := by
  intro m
  induction m with
  | zero =>
    intro left A R s hI h
    obtain rfl : left = 0 := by have := hle 0 left A R hI; omega
    exact ⟨A, R, s, hI, h⟩
  | succ m ih =>
    intro left A R s hI h
    have hl := hle _ _ _ _ hI
    change dfsStep dP hP i m (rowDFS dP hP i fin m) left A R s % 2 = 1 at h
    unfold dfsStep at h
    have h1 : Nat.blt (m + 1) left = false := by
      cases hb : Nat.blt (m + 1) left
      · rfl
      · exact absurd (Nat.blt_eq.mp hb) (by omega)
    rw [h1, Bool.cond_false] at h
    by_cases hx : inX (i + m + 1)
    · obtain ⟨hl0, hR, hc, hI'⟩ := hin m left A R hI hx
      have hcond : (Nat.blt 0 left && Nat.blt 0 (fldN R (i + m + 1)) && closedOk dP hP i A (i + m + 1)) = true := by
        simp only [Bool.and_eq_true, Nat.blt_eq, hc, and_true]; exact ⟨hl0, hR⟩
      rw [hcond, Bool.cond_true, forceN_eq] at h
      generalize hr1 : rowDFS dP hP i fin m (left - 1) _ _ s = r1 at h
      cases hb : Nat.beq (r1 % 2) 0
      · rw [hb, Bool.cond_false] at h
        have := Nat.ne_of_beq_eq_false hb
        exact ih _ _ _ _ hI' (by rw [hr1]; omega)
      · rw [hb, Bool.cond_true] at h
        have := Nat.eq_of_beq_eq_true hb; omega
    · have hI' := hout m left A R hI hx
      cases hcond : (Nat.blt 0 left && Nat.blt 0 (fldN R (i + m + 1)) && closedOk dP hP i A (i + m + 1))
      · rw [hcond, Bool.cond_false] at h; exact ih _ _ _ _ hI' h
      · rw [hcond, Bool.cond_true, forceN_eq] at h
        generalize rowDFS dP hP i fin m (left - 1) _ _ s = r1 at h
        cases hb : Nat.beq (r1 % 2) 0
        · rw [hb, Bool.cond_false] at h; exact ih _ _ _ _ hI' h
        · rw [hb, Bool.cond_true] at h
          have := Nat.eq_of_beq_eq_true hb; omega

def typ (dP hP : ℕ) (v : Fin 10) : ℕ × ℕ := (fldN dP v, fldN hP v)

variable {dP hP cP : ℕ}

theorem typePres_d {σ : Equiv.Perm (Fin 10)} (hσ : TypePres (typ dP hP) σ) (v : Fin 10) :
    fldN dP (σ v) = fldN dP v := congrArg Prod.fst (hσ v)

theorem typePres_h {σ : Equiv.Perm (Fin 10)} (hσ : TypePres (typ dP hP) σ) (v : Fin 10) :
    fldN hP (σ v) = fldN hP v := congrArg Prod.snd (hσ v)

theorem card_filter_perm (σ : Equiv.Perm (Fin 10)) (p : Fin 10 → Prop) [DecidablePred p] :
    (univ.filter fun b => p (σ b)).card = (univ.filter p).card := by
  rw [card_filter, card_filter]; exact Equiv.sum_comp σ (fun b => if p b then 1 else 0)

def LocalH.relabel (L : LocalH dP hP cP) (σ : Equiv.Perm (Fin 10)) (hσ : TypePres (typ dP hP) σ)
    (hc : ∀ v : Fin 10, (fldN cP v : ℤ) = fldN dP v - 1 - fldN hP v) : LocalH dP hP cP where
  H a b := L.H (σ a) (σ b)
  symm a b h := L.symm _ _ h
  irrefl a := L.irrefl _
  deg v := by
    rw [card_filter_perm σ (L.H (σ v) ·), L.deg]; exact typePres_h hσ v
  T := L.T
  cardT := L.cardT
  X v := L.X (σ v)
  cross v := by
    rw [L.cross]
    have h1 := hc v; have h2 := hc (σ v)
    rw [typePres_d hσ, typePres_h hσ] at h2; omega
  pair a b hab := by
    refine (L.pair (σ a) (σ b) (σ.injective.ne hab)).trans (le_of_eq ?_)
    unfold bH
    beta_reduce
    rw [typePres_d hσ a, typePres_d hσ b]
    congr 1
    exact (Equiv.sum_comp σ (fun w => if L.H (σ a) w ∧ L.H (σ b) w then (1 : ℤ) else 0)).symm
  dRange v := by have := L.dRange (σ v); rwa [typePres_d hσ] at this

def belowAt (i m : ℕ) (v w : Fin 10) : Prop := w.val < i ∨ (w.val = i ∧ i + m < v.val)

instance (i m : ℕ) (v w : Fin 10) : Decidable (belowAt i m v w) := inferInstanceAs (Decidable (_ ∨ _))

def EncRow (H : Fin 10 → Fin 10 → Prop) (i m A : ℕ) : Prop :=
  ∀ v j : Fin 10, A.testBit (16 * v.val + j.val) = true ↔ (H v j ∧ (belowAt i m v j ∨ belowAt i m j v))

def EncRowR (H : Fin 10 → Fin 10 → Prop) [DecidableRel H] (hP i m R : ℕ) : Prop :=
  ∀ v : Fin 10, i ≤ v.val → fldN R v + (univ.filter fun w => belowAt i m v w ∧ H v w).card = fldN hP v

def cntRow (H : Fin 10 → Fin 10 → Prop) [DecidableRel H] (i : Fin 10) (m : ℕ) : ℕ :=
  (univ.filter fun p : Fin 10 => i.val < p.val ∧ p.val ≤ i.val + m ∧ H i p).card

theorem cntRow_le (H : Fin 10 → Fin 10 → Prop) [DecidableRel H] (i : Fin 10) (m : ℕ) : cntRow H i m ≤ m := by
  unfold cntRow
  calc _ ≤ (Ioc i.val (i.val + m)).card := card_le_card_of_injOn (fun p => p.val)
          (fun p hp => by simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp; simp only [coe_Ioc, Set.mem_Ioc]; omega)
          (fun a _ b _ h => Fin.ext h)
    _ = m := by simp

theorem cntRow_succ (H : Fin 10 → Fin 10 → Prop) [DecidableRel H] (i p : Fin 10) (m : ℕ) (hp : p.val = i.val + m + 1) :
    cntRow H i (m + 1) = cntRow H i m + (if H i p then 1 else 0) := by
  unfold cntRow
  have hsplit : (univ.filter fun q : Fin 10 => i.val < q.val ∧ q.val ≤ i.val + (m + 1) ∧ H i q) =
      (univ.filter fun q : Fin 10 => i.val < q.val ∧ q.val ≤ i.val + m ∧ H i q) ∪
        (univ.filter fun q : Fin 10 => q = p ∧ H i q) := by
    ext q
    simp only [mem_union, mem_filter, mem_univ, true_and]
    have : q = p ↔ q.val = p.val := Fin.ext_iff
    by_cases hq : H i q <;> simp only [hq, and_true, and_false, or_false]
    omega
  rw [hsplit, card_union_of_disjoint (disjoint_filter.2 fun q _ h1 h2 => by
    have := congrArg Fin.val h2.1; omega)]
  congr 1
  split_ifs with h
  · rw [card_eq_one]
    refine ⟨p, ?_⟩
    ext q
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h' => h'.1, fun e => ⟨e, e ▸ h⟩⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro q _ hq
    exact h (hq.1 ▸ hq.2)

def RowInv (H : Fin 10 → Fin 10 → Prop) [DecidableRel H] (hP : ℕ) (i : Fin 10) (m left A R : ℕ) : Prop :=
  i.val + m ≤ 9 ∧ left = cntRow H i m ∧ EncRow H i m A ∧ EncRowR H hP i m R

variable (L : LocalH dP hP cP)

def LocalH.SG : SimpleGraph (Fin 10) where
  Adj := L.H
  symm := ⟨fun a b h => L.symm a b h⟩
  loopless := ⟨fun a => L.irrefl a⟩

theorem start_inv (i : Fin 10) (A R : ℕ) (hA : Encodes L.H i A) (hR : EncodesR L.H hP i R) :
    RowInv L.H hP i (9 - i.val) (fldN R i) A R := by
  have hi := i.isLt
  refine ⟨by omega, ?_, fun v j => (hA v j).trans (and_congr_right' ?_), fun v hv => ?_⟩
  · have h1 := hR i le_rfl
    rw [← L.deg] at h1
    have hsplit : (univ.filter (L.H i ·)) = (univ.filter fun w : Fin 10 => w.val < i.val ∧ L.H i w) ∪
        (univ.filter fun p : Fin 10 => i.val < p.val ∧ p.val ≤ i.val + (9 - i.val) ∧ L.H i p) := by
      ext w
      simp only [mem_union, mem_filter, mem_univ, true_and]
      have hw := w.isLt
      constructor
      · intro h
        have : w ≠ i := fun e => L.irrefl i (e ▸ h)
        have : w.val ≠ i.val := fun e => this (Fin.ext e)
        by_cases hw' : w.val < i.val
        · exact Or.inl ⟨hw', h⟩
        · exact Or.inr ⟨by omega, by omega, h⟩
      · rintro (⟨-, h⟩ | ⟨-, -, h⟩) <;> exact h
    rw [hsplit, card_union_of_disjoint (disjoint_filter.2 fun q _ h1 h2 => by omega)] at h1
    unfold cntRow; omega
  · have := v.isLt; have := j.isLt; unfold belowAt; omega
  · rw [← hR v hv]
    congr 2
    refine filter_congr fun w _ => and_congr_left' ?_
    have := v.isLt; unfold belowAt; omega

theorem end_inv (i : Fin 10) (A R : ℕ) (h : RowInv L.H hP i 0 0 A R) :
    Encodes L.H (i.val + 1) A ∧ EncodesR L.H hP (i.val + 1) R := by
  obtain ⟨-, -, hA, hR⟩ := h
  refine ⟨fun v j => (hA v j).trans ?_, fun v hv => ?_⟩
  · by_cases hvj : L.H v j
    · have hne : v.val ≠ j.val := fun e => by have e' := Fin.ext e; subst e'; exact L.irrefl _ hvj
      simp only [hvj, true_and]; unfold belowAt; omega
    · simp only [hvj, false_and]
  · rw [← hR v (by omega)]
    congr 2
    refine filter_congr fun w _ => and_congr_left' ?_
    unfold belowAt; omega

theorem row_path (i : Fin 10) (hcan : CanonRow (typ dP hP) L.SG i) (fin : ℕ → ℕ → ℕ → ℕ → ℕ) (A R s : ℕ)
    (hA : Encodes L.H i A) (hR : EncodesR L.H hP i R)
    (h : rowDFS dP hP i fin (9 - i.val) (fldN R i) A R s % 2 = 1) :
    ∃ A' R' s', Encodes L.H (i.val + 1) A' ∧ EncodesR L.H hP (i.val + 1) R' ∧ fin 0 A' R' s' % 2 = 1 := by
  suffices key : ∃ A' R' s', RowInv L.H hP i 0 0 A' R' ∧ fin 0 A' R' s' % 2 = 1 by
    obtain ⟨A', R', s', hI, hf⟩ := key
    exact ⟨A', R', s', (end_inv L i A' R' hI).1, (end_inv L i A' R' hI).2, hf⟩
  refine rowDFS_path dP hP i fin (fun n => ∃ hn : n < 10, L.H i ⟨n, hn⟩)
    (RowInv L.H hP i) (fun m left A R h => h.2.1 ▸ cntRow_le _ _ _) ?_ ?_ _ _ _ _ s (start_inv L i A R hA hR) h
  ·
    rintro m left A R ⟨hm, hl, hA, hR⟩ ⟨hp10, hip⟩
    set p : Fin 10 := ⟨i.val + m + 1, hp10⟩ with hpdef
    have hpv : p.val = i.val + m + 1 := rfl
    have hpi : L.H p i := L.symm _ _ hip
    have hcnt := cntRow_succ L.H i p m hpv
    simp only [hip, ↓reduceIte] at hcnt
    refine ⟨by omega, ?_, ?_, ⟨by omega, by omega, ?_, ?_⟩⟩
    ·
      have h1 := hR p (by omega)
      rw [← L.deg] at h1
      have hlt : (univ.filter fun w => belowAt i (m + 1) p w ∧ L.H p w).card < (univ.filter (L.H p ·)).card := by
        refine card_lt_card ((ssubset_iff_of_subset (fun w hw => ?_)).2 ⟨i, ?_, ?_⟩)
        · rw [mem_filter] at hw ⊢; exact ⟨mem_univ _, hw.2.2⟩
        · simp only [mem_filter, mem_univ, true_and]; exact hpi
        · simp only [mem_filter, mem_univ, true_and, not_and]; intro hb; unfold belowAt at hb; omega
      change fldN R p.val + _ = _ at h1
      change 0 < fldN R p.val
      omega
    ·
      unfold closedOk
      rw [allN_iff]
      intro k hk
      by_cases hpk : i.val + m + 1 < k
      · cases hsk : sameKey dP hP i A (i.val + m + 1) k
        · simp
        · set kf : Fin 10 := ⟨k, hk⟩
          unfold sameKey at hsk
          simp only [Bool.and_eq_true, Nat.beq_eq] at hsk
          obtain ⟨⟨hd, hh⟩, hkey⟩ := hsk
          have hsim : Sim (typ dP hP) L.SG i.val p kf := by
            refine ⟨Prod.ext hd hh, fun r hr => ?_⟩
            have hb := congrArg (fun x => x.testBit r.val) hkey
            rw [testBit_key _ _ _ _ hr (by omega), testBit_key _ _ _ _ hr (by omega)] at hb
            have e1 := hA p r; have e2 := hA kf r
            change A.testBit (16 * p.val + r.val) = true ↔ _ at e1
            change A.testBit (16 * k + r.val) = true ↔ _ at e2
            have hbp : belowAt i (m + 1) p r := Or.inl hr
            have hbk : belowAt i (m + 1) kf r := Or.inl hr
            change L.H r p ↔ L.H r kf
            constructor
            · intro h'; exact L.symm _ _ ((e2.1 (hb ▸ e1.2 ⟨L.symm _ _ h', Or.inl hbp⟩)).1)
            · intro h'; exact L.symm _ _ ((e1.1 (hb.symm ▸ e2.2 ⟨L.symm _ _ h', Or.inl hbk⟩)).1)
          have hik : L.H i kf := hcan p kf (by change i.val < i.val + m + 1; omega) (by change p.val < k; omega) hsim hip
          have hbit : A.testBit (16 * i.val + k) = true := (hA i kf).2 ⟨hik, Or.inr (Or.inr ⟨rfl, by omega⟩)⟩
          simp [bitN_eq, hbit]
      · have hb : Nat.blt (i.val + m + 1) k = false := by
          cases hb : Nat.blt (i.val + m + 1) k
          · rfl
          · exact absurd (Nat.blt_eq.mp hb) hpk
        simp [hb]
    ·
      intro v j
      rw [testBit_or_pow, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, hA v j]
      have hv := v.isLt; have hj := j.isLt
      have e1 : (16 * i.val + (i.val + m + 1) = 16 * v.val + j.val) ↔ (v.val = i.val ∧ j.val = i.val + m + 1) := by
        omega
      have e2 : (16 * (i.val + m + 1) + i.val = 16 * v.val + j.val) ↔ (v.val = i.val + m + 1 ∧ j.val = i.val) := by
        omega
      rw [e1, e2]
      by_cases hvj : L.H v j
      · simp only [hvj, true_and]; unfold belowAt; omega
      · simp only [hvj, false_and, false_or, iff_false, not_or, not_and]
        refine ⟨fun h1 h2 => hvj ?_, fun h1 h2 => hvj ?_⟩
        · rw [show v = i from Fin.ext h1, show j = p from Fin.ext h2]; exact hip
        · rw [show v = p from Fin.ext h1, show j = i from Fin.ext h2]; exact hpi
    ·
      intro v hv
      have hR0 : 0 < fldN R p := by
        have h1 := hR p (by omega)
        rw [← L.deg] at h1
        have hlt : (univ.filter fun w => belowAt i (m + 1) p w ∧ L.H p w).card < (univ.filter (L.H p ·)).card := by
          refine card_lt_card ((ssubset_iff_of_subset (fun w hw => ?_)).2 ⟨i, ?_, ?_⟩)
          · rw [mem_filter] at hw ⊢; exact ⟨mem_univ _, hw.2.2⟩
          · simp only [mem_filter, mem_univ, true_and]; exact hpi
          · simp only [mem_filter, mem_univ, true_and, not_and]; intro hb; unfold belowAt at hb; omega
        change fldN R p.val + _ = _ at h1
        omega
      rw [fldN_sub_pow R _ hR0]
      have h1 := hR v hv
      by_cases hvp : v.val = i.val + m + 1
      · have hvp' : v = p := Fin.ext hvp
        subst hvp'
        simp only [↓reduceIte]
        have hins : (univ.filter fun w => belowAt i m p w ∧ L.H p w) =
            insert i (univ.filter fun w => belowAt i (m + 1) p w ∧ L.H p w) := by
          ext w
          simp only [mem_insert, mem_filter, mem_univ, true_and]
          by_cases hw : w = i
          · subst hw; simp only [true_or, iff_true]; exact ⟨Or.inr ⟨rfl, by omega⟩, hpi⟩
          · have hw' : w.val ≠ i.val := fun e => hw (Fin.ext e)
            simp only [hw, false_or]; unfold belowAt
            constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
        have hni : i ∉ (univ.filter fun w => belowAt i (m + 1) p w ∧ L.H p w) := by
          simp only [mem_filter, mem_univ, true_and, not_and]
          intro hb
          unfold belowAt at hb
          omega
        rw [hins, card_insert_of_notMem hni]
        omega
      · have hvp' : ¬ (v.val = p.val) := hvp
        simp only [hvp', ↓reduceIte, Nat.sub_zero]
        rw [← h1]
        congr 2
        refine filter_congr fun w _ => and_congr_left' ?_
        unfold belowAt; omega
  ·
    rintro m left A R ⟨hm, hl, hA, hR⟩ hx
    have hp10 : i.val + m + 1 < 10 := by omega
    set p : Fin 10 := ⟨i.val + m + 1, hp10⟩
    have hnip : ¬ L.H i p := fun h => hx ⟨hp10, h⟩
    have hnpi : ¬ L.H p i := fun h => hnip (L.symm _ _ h)
    have hcnt := cntRow_succ L.H i p m rfl
    simp only [hnip, ↓reduceIte, Nat.add_zero] at hcnt
    refine ⟨by omega, by omega, fun v j => (hA v j).trans ?_, fun v hv => ?_⟩
    · by_cases hvj : L.H v j
      · have n1 : ¬ (v.val = i.val ∧ j.val = i.val + m + 1) := fun ⟨h1, h2⟩ =>
          hnip (by rwa [show v = i from Fin.ext h1, show j = p from Fin.ext h2] at hvj)
        have n2 : ¬ (v.val = i.val + m + 1 ∧ j.val = i.val) := fun ⟨h1, h2⟩ =>
          hnpi (by rwa [show v = p from Fin.ext h1, show j = i from Fin.ext h2] at hvj)
        simp only [hvj, true_and]; unfold belowAt; omega
      · simp only [hvj, false_and]
    · rw [← hR v hv]
      congr 2
      refine filter_congr fun w _ => ⟨fun ⟨h1, h2⟩ => ⟨?_, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
      · unfold belowAt at h1 ⊢
        rcases h1 with h1 | ⟨h1, h3⟩
        · exact Or.inl h1
        · by_cases hvp : v.val = i.val + m + 1
          · exact absurd (by rwa [show v = p from Fin.ext hvp, show w = i from Fin.ext h1] at h2) hnpi
          · exact Or.inr ⟨h1, by omega⟩
      · unfold belowAt at h1 ⊢; omega

theorem keeps_encodes {σ : Equiv.Perm (Fin 10)} {i : ℕ} (hσ : ∀ r : Fin 10, r.val < i → ∀ a, (L.H (σ r) (σ a) ↔ L.H r a))
    {A R : ℕ} (hA : Encodes L.H i A) (hR : EncodesR L.H hP i R) :
    Encodes (fun a b => L.H (σ a) (σ b)) i A ∧ EncodesR (fun a b => L.H (σ a) (σ b)) hP i R := by
  have key : ∀ a b : Fin 10, (a.val < i ∨ b.val < i) → (L.H (σ a) (σ b) ↔ L.H a b) := by
    rintro a b (h | h)
    · exact hσ a h b
    · exact ⟨fun h' => L.symm _ _ ((hσ b h a).1 (L.symm _ _ h')), fun h' => L.symm _ _ ((hσ b h a).2 (L.symm _ _ h'))⟩
  refine ⟨fun v j => (hA v j).trans ?_, fun v hv => ?_⟩
  · by_cases hvj : v.val < i ∨ j.val < i
    · simp only [hvj, and_true, key v j hvj]
    · simp only [hvj, and_false]
  · rw [← hR v hv]
    congr 2
    exact filter_congr fun w _ => and_congr_right fun hw => key v w (Or.inr hw)

theorem genRows_complete (hc : ∀ v : Fin 10, (fldN cP v : ℤ) = fldN dP v - 1 - fldN hP v) (leafOk : ℕ → ℕ → Bool) :
    ∀ (t : ℕ) (L : LocalH dP hP cP) (i A R s : ℕ), i + t ≤ 10 → Encodes L.H i A → EncodesR L.H hP i R →
      genRows leafOk dP hP cP t i A R s % 2 = 1 →
      ∃ σ : Equiv.Perm (Fin 10), TypePres (typ dP hP) σ ∧ (∀ v : Fin 10, v.val < i → σ v = v) ∧
        ∃ A' R', Encodes (fun a b => L.H (σ a) (σ b)) (i + t) A' ∧
          EncodesR (fun a b => L.H (σ a) (σ b)) hP (i + t) R' ∧ leafOk A' R' = true := by
  intro t
  induction t with
  | zero =>
    intro L i A R s _ hA hR h
    change (2 * s + cond (leafOk A R) 1 0) % 2 = 1 at h
    refine ⟨1, typePres_one _, fun _ _ => rfl, A, R, hA, hR, ?_⟩
    cases hl : leafOk A R
    · rw [hl] at h; simp at h
    · rfl
  | succ t ih =>
    intro L i A R s hit hA hR h
    have hi : i < 10 := by omega
    let iF : Fin 10 := ⟨i, hi⟩
    obtain ⟨σ, ⟨hσ, hfix, hkeep⟩, hcan⟩ :=
      row_step (typ dP hP) L.SG i iF (fun r h1 h2 => absurd h2 (by change ¬ r.val < i; omega))
    let L' := L.relabel σ hσ hc
    obtain ⟨hA', hR'⟩ := keeps_encodes L (σ := σ) (fun r hr a => hkeep r hr a) hA hR
    have hcan' : CanonRow (typ dP hP) L'.SG iF := hcan iF le_rfl (by change i < i + 1; omega)
    change rowDFS dP hP i (finRow dP cP i (genRows leafOk dP hP cP t (i + 1))) (9 - i) (fldN R i) A R s % 2 = 1 at h
    obtain ⟨A1, R1, s1, hA1, hR1, hf⟩ := row_path L' iF hcan' _ A R s hA' hR' h
    have hend : finRow dP cP i (genRows leafOk dP hP cP t (i + 1)) 0 A1 R1 s1 =
        genRows leafOk dP hP cP t (i + 1) A1 R1 (s1 / 1024) := by
      unfold finRow
      rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true]
      exact rowEnd_local L' i hi A1 R1 hA1 hR1 _ s1
    rw [hend] at hf
    obtain ⟨π, hπ, hπfix, A', R', hA'', hR'', hok⟩ := ih L' (i + 1) A1 R1 (s1 / 1024) (by omega) hA1 hR1 hf
    refine ⟨σ * π, typePres_mul _ hσ hπ, fun v hv => ?_, A', R', ?_, ?_, hok⟩
    · rw [Equiv.Perm.mul_apply, hπfix v (by omega), hfix v (by change v.val ≤ i; omega)]
    · rw [show i + (t + 1) = i + 1 + t by omega]; exact hA''
    · rw [show i + (t + 1) = i + 1 + t by omega]; exact hR''

end LeapsInBounds.Proofs.BookRamsey4722.Gen
