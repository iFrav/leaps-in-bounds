module

public import LeapsInBounds.Proofs.BookRamsey4722.No7QNF
public import LeapsInBounds.Proofs.BookRamsey4722.No7QBitComp
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No7

open Finset No7D

def ind7 (s : Finset (Fin 7)) (i : Nat) : Bool := if h : i < 7 then decide ((⟨i, h⟩ : Fin 7) ∈ s) else false
def ind14 (s : Finset (Fin 14)) (i : Nat) : Bool := if h : i < 14 then decide ((⟨i, h⟩ : Fin 14) ∈ s) else false

theorem ind7_inter (s t : Finset (Fin 7)) (i : Nat) : ind7 (s ∩ t) i = (ind7 s i && ind7 t i) := by
  unfold ind7; split <;> simp [Bool.decide_and]

theorem ind14_inter (s t : Finset (Fin 14)) (i : Nat) : ind14 (s ∩ t) i = (ind14 s i && ind14 t i) := by
  unfold ind14; split <;> simp [Bool.decide_and]

theorem card_eq_sum {n : ℕ} (s : Finset (Fin n)) : s.card = ∑ k : Fin n, (decide (k ∈ s)).toNat := by
  have e : s = univ.filter fun k => k ∈ s := by ext; simp
  conv_lhs => rw [e]
  rw [card_filter]
  exact sum_congr rfl fun k _ => by by_cases h : k ∈ s <;> simp [h]

theorem sum14_fin (f : ℕ → ℕ) : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 +
    f 13 = ∑ u : Fin 14, f u := by
  simp [Fin.sum_univ_succ]; ring

theorem sum7_fin (f : ℕ → ℕ) : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 = ∑ u : Fin 7, f u := by
  simp [Fin.sum_univ_succ]; ring

theorem card7 (s : Finset (Fin 7)) : s.card = (ind7 s 0).toNat + (ind7 s 1).toNat + (ind7 s 2).toNat +
    (ind7 s 3).toNat + (ind7 s 4).toNat + (ind7 s 5).toNat + (ind7 s 6).toNat := by
  rw [card_eq_sum, sum7_fin fun n => (ind7 s n).toNat]
  exact sum_congr rfl fun u _ => by simp [ind7, u.isLt]

theorem card14 (s : Finset (Fin 14)) : s.card = (ind14 s 0).toNat + (ind14 s 1).toNat + (ind14 s 2).toNat +
    (ind14 s 3).toNat + (ind14 s 4).toNat + (ind14 s 5).toNat + (ind14 s 6).toNat + (ind14 s 7).toNat +
    (ind14 s 8).toNat + (ind14 s 9).toNat + (ind14 s 10).toNat + (ind14 s 11).toNat + (ind14 s 12).toNat +
    (ind14 s 13).toNat := by
  rw [card_eq_sum, sum14_fin fun n => (ind14 s n).toNat]
  exact sum_congr rfl fun u _ => by simp [ind14, u.isLt]

theorem bt_bitsN' (f : Nat → Bool) (n u : Nat) : bt (bitsN f n) u = (decide (u < n) && f u) := by
  by_cases h : u < n
  · rw [bt_bitsN f h]; simp [h]
  · rw [bt_high (bitsN_lt f n) (by omega)]; simp [h]

theorem land_bits (f g : Nat → Bool) (n : Nat) :
    Nat.land (bitsN f n) (bitsN g n) = bitsN (fun u => f u && g u) n :=
  eq_of_bt fun i => by rw [bt_land, bt_bitsN', bt_bitsN', bt_bitsN']; cases decide (i < n) <;> simp

theorem pop7_bits (f : Nat → Bool) : pop7 (bitsN f 7) = (f 0).toNat + (f 1).toNat + (f 2).toNat + (f 3).toNat +
    (f 4).toNat + (f 5).toNat + (f 6).toNat := by
  rw [pop7_eq _ (Nat.lt_of_lt_of_eq (bitsN_lt f 7) (by decide))]
  simp only [bt_bitsN']; rfl

theorem pop14_bits (f : Nat → Bool) : pop14 (bitsN f 14) = (f 0).toNat + (f 1).toNat + (f 2).toNat + (f 3).toNat +
    (f 4).toNat + (f 5).toNat + (f 6).toNat + (f 7).toNat + (f 8).toNat + (f 9).toNat + (f 10).toNat +
    (f 11).toNat + (f 12).toNat + (f 13).toNat := by
  rw [pop14_eq (bitsN14 f)]
  simp only [bt_bitsN']; rfl

theorem pop7_ind (s t : Finset (Fin 7)) : pop7 (Nat.land (bitsN (ind7 s) 7) (bitsN (ind7 t) 7)) = (s ∩ t).card := by
  rw [land_bits, pop7_bits, card7]; simp only [ind7_inter]

theorem pop7_ind1 (s : Finset (Fin 7)) : pop7 (bitsN (ind7 s) 7) = s.card := by
  rw [pop7_bits, card7]

theorem pop14_ind (s t : Finset (Fin 14)) :
    pop14 (Nat.land (bitsN (ind14 s) 14) (bitsN (ind14 t) 14)) = (s ∩ t).card := by
  rw [land_bits, pop14_bits, card14]; simp only [ind14_inter]

theorem pop14_ind1 (s : Finset (Fin 14)) : pop14 (bitsN (ind14 s) 14) = s.card := by
  rw [pop14_bits, card14]

theorem ble_true {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := by rw [Nat.ble_eq]; exact h

theorem lt128 (f : Nat → Bool) : bitsN f 7 < 128 := Nat.lt_of_lt_of_eq (bitsN_lt f 7) (by decide)

namespace Wit

variable (W : Wit)

def colS (w : Nat) : Finset (Fin 7) := if h : w < 14 then W.col ⟨w, h⟩ else ∅
def XS (i : Nat) : Finset (Fin 14) := if h : i < 7 then W.X ⟨i, h⟩ else ∅
def BS (w : Nat) : Finset (Fin 14) := if h : w < 14 then W.B ⟨w, h⟩ else ∅
def AS (i : Nat) : Finset (Fin 7) := if h : i < 7 then W.A ⟨i, h⟩ else ∅

def msk (w : Nat) : Nat := bitsN (ind7 (W.colS w)) 7
def xr (i : Nat) : Nat := bitsN (ind14 (W.XS i)) 14
def br (w : Nat) : Nat := bitsN (ind14 (W.BS w)) 14
def ar (i : Nat) : Nat := bitsN (ind7 (W.AS i)) 7

theorem ind_col {w i : Nat} (hw : w < 14) (hi : i < 7) : ind7 (W.colS w) i = ind14 (W.XS i) w := by
  simp only [ind7, ind14, colS, XS, hw, hi, dite_true]
  exact decide_eq_decide.2 (W.mem_col _ _)

theorem bt_mk {w i : Nat} (hi : i < 7) : bt (W.msk w) i = ind7 (W.colS w) i := bt_bitsN _ hi

theorem card_colS {w : Nat} (hw : w < 14) : (W.colS w).card = 3 := by
  simp only [colS, hw, dite_true]; exact W.hcol _

theorem mk_tab {w : Nat} (hw : w < 14) : tIdx (W.msk w) < 35 ∧ tri (tIdx (W.msk w)) = W.msk w :=
  tIdx_tab _ (lt128 _) (by rw [msk, pop7_ind1, W.card_colS hw])

def RuleN (a : Nat) : Prop :=
  ∀ k, k < 14 → (∀ j, j < k → bt (W.msk (ordB j)) (2 * a + 1) = bt (W.msk (ordB j)) (2 * a + 2)) →
    bt (W.msk (ordB k)) (2 * a + 2) = true → bt (W.msk (ordB k)) (2 * a + 1) = true

def NFc (c : Code) : Prop :=
  (∀ w v : Fin 14, v ∈ W.B w ↔ No7D.Phi c w v = true) ∧
    W.col 2 = {0, 1, 2} ∧ W.col 3 = {0, 3, 4} ∧ W.col 4 = {0, 5, 6} ∧
    ∀ w : Fin 14, ((0 : Fin 7) ∈ W.col w ↔ No7D.Psi c w = true)

theorem mem_col_perm (σ : Equiv.Perm (Fin 7)) (w : Fin 14) (i : Fin 7) : i ∈ (W.perm σ).col w ↔ σ i ∈ W.col w := by
  rw [Wit.mem_col, Wit.mem_col, perm_X]

structure GoodSwap (σ : Equiv.Perm (Fin 7)) (sw : Nat → Nat) : Prop where
  h0 : σ 0 = 0
  hp2 : ∀ i : Fin 7, σ i ∈ ({0, 1, 2} : Finset (Fin 7)) ↔ i ∈ ({0, 1, 2} : Finset (Fin 7))
  hp3 : ∀ i : Fin 7, σ i ∈ ({0, 3, 4} : Finset (Fin 7)) ↔ i ∈ ({0, 3, 4} : Finset (Fin 7))
  hp4 : ∀ i : Fin 7, σ i ∈ ({0, 5, 6} : Finset (Fin 7)) ↔ i ∈ ({0, 5, 6} : Finset (Fin 7))
  hsw : ∀ i : Fin 7, ((σ i : Fin 7) : Nat) = sw i
  hlt : ∀ i, i < 7 → sw i < 7

theorem perm_NFc {σ : Equiv.Perm (Fin 7)} {sw : Nat → Nat} (hσ : GoodSwap σ sw) {c : Code} (h : W.NFc c) :
    (W.perm σ).NFc c := by
  obtain ⟨hB, h2, h3, h4, hi⟩ := h
  refine ⟨hB, ?_, ?_, ?_, fun w => ?_⟩
  · ext i; rw [mem_col_perm, h2, hσ.hp2]
  · ext i; rw [mem_col_perm, h3, hσ.hp3]
  · ext i; rw [mem_col_perm, h4, hσ.hp4]
  · rw [mem_col_perm, hσ.h0, hi]

theorem bt_mk_perm {σ : Equiv.Perm (Fin 7)} {sw : Nat → Nat} (hσ : GoodSwap σ sw) {w i : Nat} (hw : w < 14)
    (hi : i < 7) : bt ((W.perm σ).msk w) i = bt (W.msk w) (sw i) := by
  rw [bt_mk _ hi, bt_mk _ (hσ.hlt i hi)]
  simp only [ind7, colS, hw, hi, hσ.hlt i hi, dite_true]
  apply decide_eq_decide.2
  rw [mem_col_perm]
  have : σ ⟨i, hi⟩ = ⟨sw i, hσ.hlt i hi⟩ := Fin.ext (hσ.hsw _)
  rw [this]

theorem rule_swap {σ : Equiv.Perm (Fin 7)} {sw : Nat → Nat} (hσ : GoodSwap σ sw) (a : Nat)
    (hp : sw (2 * a + 1) = 2 * a + 2) (hq : sw (2 * a + 2) = 2 * a + 1) (ha : a < 3) :
    W.RuleN a ∨ (W.perm σ).RuleN a := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2⟩ := hno
  simp only [RuleN, not_forall, Bool.not_eq_true, exists_prop] at h1 h2
  obtain ⟨k1, hk1, hpre1, hq1, hp1⟩ := h1
  obtain ⟨k2, hk2, hpre2, hq2, hp2⟩ := h2
  have hb : ∀ j, j < 14 → ∀ i, (i = 2 * a + 1 ∨ i = 2 * a + 2) →
      bt ((W.perm σ).msk (ordB j)) i = bt (W.msk (ordB j)) (sw i) := fun j hj i hi =>
    W.bt_mk_perm hσ (ord_tab j hj).1 (by omega)
  rw [hb k2 hk2 _ (Or.inr rfl), hq] at hq2
  rw [hb k2 hk2 _ (Or.inl rfl), hp] at hp2
  rcases Nat.lt_trichotomy k1 k2 with h | h | h
  · have := hpre2 k1 h
    rw [hb k1 hk1 _ (Or.inl rfl), hb k1 hk1 _ (Or.inr rfl), hp, hq] at this
    rw [hq1, hp1] at this; exact absurd this (by decide)
  · subst h; rw [hq1] at hp2; exact absurd hp2 (by decide)
  · have := hpre1 k2 h
    rw [hq2, hp2] at this; exact absurd this (by decide)

theorem rule_keep {σ : Equiv.Perm (Fin 7)} {sw : Nat → Nat} (hσ : GoodSwap σ sw) (b : Nat)
    (hp : sw (2 * b + 1) = 2 * b + 1) (hq : sw (2 * b + 2) = 2 * b + 2) (hb : b < 3) (h : W.RuleN b) :
    (W.perm σ).RuleN b := by
  intro k hk hpre hq'
  have e : ∀ j, j < 14 → ∀ i, (i = 2 * b + 1 ∨ i = 2 * b + 2) → sw i = i →
      bt ((W.perm σ).msk (ordB j)) i = bt (W.msk (ordB j)) i := fun j hj i hi hs => by
    rw [W.bt_mk_perm hσ (ord_tab j hj).1 (by omega), hs]
  rw [e k hk _ (Or.inl rfl) hp]
  rw [e k hk _ (Or.inr rfl) hq] at hq'
  refine h k hk (fun j hj => ?_) hq'
  have := hpre j hj
  rwa [e j (by omega) _ (Or.inl rfl) hp, e j (by omega) _ (Or.inr rfl) hq] at this

def sw0 (i : Nat) : Nat := if i = 1 then 2 else if i = 2 then 1 else i
def sw1 (i : Nat) : Nat := if i = 3 then 4 else if i = 4 then 3 else i
def sw2 (i : Nat) : Nat := if i = 5 then 6 else if i = 6 then 5 else i

theorem good0 : GoodSwap (Equiv.swap 1 2) sw0 :=
  ⟨by decide, by decide, by decide, by decide, by decide, fun i hi => by unfold sw0; split_ifs <;> omega⟩
theorem good1 : GoodSwap (Equiv.swap 3 4) sw1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, fun i hi => by unfold sw1; split_ifs <;> omega⟩
theorem good2 : GoodSwap (Equiv.swap 5 6) sw2 :=
  ⟨by decide, by decide, by decide, by decide, by decide, fun i hi => by unfold sw2; split_ifs <;> omega⟩

theorem swap_nf {c : Code} (h : W.NFc c) : ∃ W' : Wit, W'.NFc c ∧ ∀ a, a < 3 → W'.RuleN a := by

  obtain ⟨W1, h1, r1⟩ : ∃ W1 : Wit, W1.NFc c ∧ W1.RuleN 0 := by
    rcases W.rule_swap good0 0 rfl rfl (by decide) with r | r
    · exact ⟨W, h, r⟩
    · exact ⟨_, W.perm_NFc good0 h, r⟩
  obtain ⟨W2, h2, r2a, r2b⟩ : ∃ W2 : Wit, W2.NFc c ∧ W2.RuleN 0 ∧ W2.RuleN 1 := by
    rcases W1.rule_swap good1 1 rfl rfl (by decide) with r | r
    · exact ⟨W1, h1, r1, r⟩
    · exact ⟨_, W1.perm_NFc good1 h1, W1.rule_keep good1 0 rfl rfl (by decide) r1, r⟩
  obtain ⟨W3, h3, r3a, r3b, r3c⟩ : ∃ W3 : Wit, W3.NFc c ∧ W3.RuleN 0 ∧ W3.RuleN 1 ∧ W3.RuleN 2 := by
    rcases W2.rule_swap good2 2 rfl rfl (by decide) with r | r
    · exact ⟨W2, h2, r2a, r2b, r⟩
    · exact ⟨_, W2.perm_NFc good2 h2, W2.rule_keep good2 0 rfl rfl (by decide) r2a,
        W2.rule_keep good2 1 rfl rfl (by decide) r2b, r⟩
  refine ⟨W3, h3, fun a ha => ?_⟩
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
  · exact r3a
  · exact r3b
  · exact r3c

def τ (k : Nat) : Nat := tIdx (W.msk (ordB k))

theorem τ_tab {k : Nat} (hk : k < 14) : W.τ k < 35 ∧ tri (W.τ k) = W.msk (ordB k) := W.mk_tab (ord_tab k hk).1

def Us : Nat → Nat
  | 0 => 7
  | k + 1 => nextU (Us k) (W.τ k)

theorem Us_tab : ∀ k, k ≤ 14 → W.Us k < 8 ∧ ∀ a, a < 3 →
    (bt (W.Us k) a = true ↔ ∀ j, j < k → bt (W.msk (ordB j)) (2 * a + 1) = bt (W.msk (ordB j)) (2 * a + 2))
  | 0, _ => ⟨show (7 : Nat) < 8 by decide, fun a ha => ⟨fun _ j hj => absurd hj (Nat.not_lt_zero _), fun _ => by
      show bt 7 a = true
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;> decide⟩⟩
  | k + 1, hk => by
    obtain ⟨hlt, hbit⟩ := Us_tab k (by omega)
    obtain ⟨ht, htri⟩ := W.τ_tab (k := k) (by omega)
    obtain ⟨h1, h2⟩ := nextU_tab (W.Us k) hlt (W.τ k) ht
    refine ⟨h1, fun a ha => ?_⟩
    have e := (allN_iff 3).1 h2 a ha
    rw [beq_iff_eq] at e
    show bt (nextU (W.Us k) (W.τ k)) a = true ↔ _
    rw [e, htri, Bool.and_eq_true, hbit a ha, beq_iff_eq]
    constructor
    · rintro ⟨h, h'⟩ j hj
      by_cases e' : j = k
      · subst e'; exact h'
      · exact h j (by omega)
    · intro h; exact ⟨fun j hj => h j (by omega), h k (by omega)⟩

section cond

variable {W} {c : Code} (hN : W.NFc c)
include hN

theorem phi_ind {w u : Nat} (hw : w < 14) (hu : u < 14) : No7D.Phi c w u = ind14 (W.BS w) u := by
  simp only [ind14, BS, hw, hu, dite_true]
  have := hN.1 ⟨w, hw⟩ ⟨u, hu⟩
  cases e : No7D.Phi c w u
  · symm; simp only [decide_eq_false_iff_not]; intro h; exact absurd (this.1 h) (by simp [e])
  · symm; simp only [decide_eq_true_eq]; exact this.2 e

theorem rowG_eq {w : Nat} (hw : w < 14) : rowG (packG c) w = W.br w := by
  rw [rowG_packG c hw]; exact bitsN_congr fun u hu => phi_ind hN hw hu

theorem kB_eq {w v : Nat} (hw : w < 14) (hv : v < 14) (hne : w ≠ v) :
    kB (packG c) w v = (W.colS w ∩ W.colS v).card := by
  unfold kB
  rw [rowG_eq hN hw, rowG_eq hN hv]
  unfold br
  rw [pop14_ind, bt_bitsN _ hv]
  have t := W.hTT ⟨w, hw⟩ ⟨v, hv⟩ (fun e => hne (congrArg Fin.val e))
  have ec : (W.colS w ∩ W.colS v) = ((univ.filter fun i => (⟨w, hw⟩ : Fin 14) ∈ W.X i) ∩
      univ.filter fun i => (⟨v, hv⟩ : Fin 14) ∈ W.X i) := by simp only [colS, hw, hv, dite_true]; rfl
  have eb : W.BS w ∩ W.BS v = W.B ⟨w, hw⟩ ∩ W.B ⟨v, hv⟩ := by simp only [BS, hw, hv, dite_true]
  rw [← ec, ← eb] at t
  unfold kv
  have ei : ind14 (W.BS w) v = decide ((⟨v, hv⟩ : Fin 14) ∈ W.B ⟨w, hw⟩) := by simp [ind14, BS, hw, hv]
  rw [ei]
  by_cases hadj : (⟨v, hv⟩ : Fin 14) ∈ W.B ⟨w, hw⟩
  · rw [if_pos hadj] at t
    rw [decide_eq_true hadj, Bool.cond_true, ble_true (by omega), Bool.cond_true]
    show 3 - _ = _; omega
  · rw [if_neg hadj] at t
    rw [decide_eq_false hadj, Bool.cond_false, ble_true (by omega), Bool.cond_true]
    show 6 - _ = _; omega

theorem psi_bt {w : Nat} (hw : w < 14) : bt (lnB (packG c) 16384 14) w = ind7 (W.colS w) 0 := by
  rw [psi_packG, bt_bitsN _ hw]
  simp only [ind7, colS, hw, dite_true, show (0 : Nat) < 7 by decide]
  have := hN.2.2.2.2 ⟨w, hw⟩
  cases e : No7D.Psi c w
  · symm; simp only [decide_eq_false_iff_not]; intro h; exact absurd (this.1 h) (by simp [e])
  · symm; simp only [decide_eq_true_eq]; exact this.2 e

theorem mk_page2 : W.msk 2 = 7 := by
  unfold msk
  rw [show ind7 (W.colS 2) = fun i => decide (i < 3) from funext fun i => by
    simp only [ind7, colS, show (2 : Nat) < 14 by decide, dite_true]
    rw [show (⟨2, _⟩ : Fin 14) = 2 from rfl, hN.2.1]
    split
    · rename_i h; apply decide_eq_decide.2; simp [Fin.ext_iff]; omega
    · rename_i h; simp; omega]
  decide

theorem mk_page3 : W.msk 3 = 25 := by
  unfold msk
  rw [show ind7 (W.colS 3) = fun i => decide (i = 0 ∨ i = 3 ∨ i = 4) from funext fun i => by
    simp only [ind7, colS, show (3 : Nat) < 14 by decide, dite_true]
    rw [show (⟨3, _⟩ : Fin 14) = 3 from rfl, hN.2.2.1]
    split
    · rename_i h; simp only [mem_insert, mem_singleton, Fin.ext_iff]; simp
    · rename_i h; simp; omega]
  decide

theorem mk_page4 : W.msk 4 = 97 := by
  unfold msk
  rw [show ind7 (W.colS 4) = fun i => decide (i = 0 ∨ i = 5 ∨ i = 6) from funext fun i => by
    simp only [ind7, colS, show (4 : Nat) < 14 by decide, dite_true]
    rw [show (⟨4, _⟩ : Fin 14) = 4 from rfl, hN.2.2.2.1]
    split
    · rename_i h; simp only [mem_insert, mem_singleton, Fin.ext_iff]; simp
    · rename_i h; simp; omega]
  decide

theorem base_ok {k : Nat} (hk : k < 14) : bt (baseB (packG c) (ordB k)) (W.τ k) = true := by
  obtain ⟨hw, -⟩ := ord_tab k hk
  obtain ⟨ht, htri⟩ := W.τ_tab hk
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := base_tab _ ht
  unfold baseB
  rw [bt_land, psi_bt hN hw]
  have e0 : bt (tri (W.τ k)) 0 = ind7 (W.colS (ordB k)) 0 := by rw [htri, W.bt_mk (by decide)]
  have hpsi : bt (cond (ind7 (W.colS (ordB k)) 0) B1 (Nat.xor FULL35 B1)) (W.τ k) = true := by
    cases e : ind7 (W.colS (ordB k)) 0
    · rw [Bool.cond_false, b2, e0, e]; rfl
    · rw [Bool.cond_true, b1, e0, e]
  rw [hpsi, Bool.true_and]
  unfold pg
  by_cases e2 : ordB k = 2
  · rw [e2, beq_self, Bool.cond_true, b4]
    have : W.τ k = 0 := by unfold τ; rw [e2, mk_page2 hN]; decide
    rw [this]; rfl
  rw [beq_false e2, Bool.cond_false]
  by_cases e3 : ordB k = 3
  · rw [e3, beq_self, Bool.cond_true, b5]
    have : W.τ k = 7 := by unfold τ; rw [e3, mk_page3 hN]; decide
    rw [this]; rfl
  rw [beq_false e3, Bool.cond_false]
  by_cases e4 : ordB k = 4
  · rw [e4, beq_self, Bool.cond_true, b6]
    have : W.τ k = 30 := by unfold τ; rw [e4, mk_page4 hN]; decide
    rw [this]; rfl
  rw [beq_false e4, Bool.cond_false, b3]

theorem sset_ok {j k : Nat} (hj : j < k) (hk : k < 14) :
    bt (sset (W.τ j) (kB (packG c) (ordB k) (ordB j))) (W.τ k) = true := by
  have hj14 : j < 14 := by omega
  obtain ⟨hw, -⟩ := ord_tab k hk
  obtain ⟨hv, -⟩ := ord_tab j hj14
  have hne : ordB k ≠ ordB j := fun e => absurd (ord_inj hk hj14 e) (by omega)
  rw [kB_eq hN hw hv hne]
  obtain ⟨ht, htri⟩ := W.τ_tab hk
  obtain ⟨ht', htri'⟩ := W.τ_tab hj14
  have hs : (W.colS (ordB k) ∩ W.colS (ordB j)).card < 4 := by
    have := card_le_card (inter_subset_left (s₁ := W.colS (ordB k)) (s₂ := W.colS (ordB j)))
    rw [W.card_colS hw] at this; omega
  rw [sset_tab _ ht _ ht' _ hs, htri, htri', msk, msk, pop7_ind]
  exact Nat.beq_refl _

end cond

theorem alw_ok (hR : ∀ a, a < 3 → W.RuleN a) {k : Nat} (hk : k < 14) :
    bt (ln ALW 35 (W.Us k)) (W.τ k) = true := by
  obtain ⟨hlt, hbit⟩ := W.Us_tab k (by omega)
  obtain ⟨ht, htri⟩ := W.τ_tab hk
  rw [alw_tab _ hlt _ ht, allN_iff]
  intro a ha
  rw [htri]
  cases e : bt (W.Us k) a
  · rfl
  · have hpre := (hbit a ha).1 e
    have r := hR a ha k hk hpre
    cases e2 : bt (W.msk (ordB k)) (2 * a + 2)
    · simp
    · rw [r e2]; rfl

theorem cond_ok {c : Code} (hN : W.NFc c) (hR : ∀ a, a < 3 → W.RuleN a) {k : Nat} (hk : k < 14) :
    W.τ k < 35 ∧ bt (Nat.land (candR (packG c) W.τ k k) (ln ALW 35 (W.Us k))) (W.τ k) = true := by
  refine ⟨(W.τ_tab hk).1, ?_⟩
  rw [bt_land, candR_bt, base_ok hN hk, W.alw_ok hR hk, Bool.true_and, Bool.and_true, allN_iff]
  exact fun j hj => sset_ok hN hj hk

theorem leaf_ok {c : Code} (hN : W.NFc c) (st : Nat → Nat) (hst : ∀ j, j < 14 → st j = W.τ j) :
    leafB (packG c) st = true := by
  have hM : ∀ w, w < 14 → tri (st (posB w)) = W.msk w := fun w hw => by
    obtain ⟨hp, ho⟩ := pos_tab w hw
    rw [hst _ hp, (W.τ_tab hp).2, ho]
  have hX : ∀ i, i < 7 → bitsN (fun w => bt (tri (st (posB w))) i) 14 = W.xr i := fun i hi =>
    bitsN_congr fun w hw => by rw [hM w hw, W.bt_mk hi, W.ind_col hw hi]
  have hd : ∀ i : Fin 7, 7 ≤ W.d i ∧ W.d i ≤ 10 := W.hd
  unfold leafB
  rw [Bool.and_eq_true]
  refine ⟨(allN_iff 7).2 fun i hi => ?_, ?_⟩
  · rw [hX i hi, xr, pop14_ind1]
    simp only [XS, hi, dite_true, W.hX]
    rfl
  · refine srchH_complete (packG c) _ _ W.ar (fun i _ => lt128 _) (fun i hi j hj => ?_) (fun i hi => ?_)
      (fun i hi => ?_) 7 0 _ rfl (fun j hj => absurd hj (Nat.not_lt_zero _))
    · rw [ar, ar, bt_bitsN _ hj, bt_bitsN _ hi]
      simp only [ind7, AS, hi, hj, dite_true]
      exact decide_eq_decide.2 (W.hAsymm _ _)
    · rw [ar, bt_bitsN _ hi]
      simp only [ind7, AS, hi, dite_true, decide_eq_false_iff_not]
      exact W.hAirr _
    · have hAc : pop7 (W.ar i) = W.d ⟨i, hi⟩ - 7 := by
        rw [ar, pop7_ind1]; simp only [AS, hi, dite_true]; exact W.hAcard _
      have hdi := hd ⟨i, hi⟩
      rw [Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨ble_true (by omega), ?_⟩, ?_⟩
      · rw [okST, allN_iff]
        intro w hw
        rw [hM w hw, hX i hi, rowG_eq hN hw, ar, msk, land_bits]
        rw [← land_bits, pop7_ind, xr, br, pop14_ind, ← msk, W.bt_mk hi, W.ind_col hw hi, ← ar, hAc]
        have t := W.hST ⟨i, hi⟩ ⟨w, hw⟩
        have e1 : W.AS i ∩ W.colS w = W.A ⟨i, hi⟩ ∩ univ.filter fun j => (⟨w, hw⟩ : Fin 14) ∈ W.X j := by
          simp only [AS, colS, hi, hw, dite_true]; rfl
        have e2 : W.XS i ∩ W.BS w = W.X ⟨i, hi⟩ ∩ W.B ⟨w, hw⟩ := by simp only [XS, BS, hi, hw, dite_true]
        rw [e1, e2]
        simp only [ind14, XS, hi, hw, dite_true]
        apply ble_true
        by_cases hx : (⟨w, hw⟩ : Fin 14) ∈ W.X ⟨i, hi⟩
        · rw [if_pos hx] at t; rw [decide_eq_true hx, Bool.cond_true]; exact t
        · rw [if_neg hx] at t; rw [decide_eq_false hx, Bool.cond_false]; simp only [Nat.add_eq] at *; omega
      · rw [okSS, allN_iff]
        intro j hj
        have hj7 : j < 7 := by omega
        have hAcj : pop7 (W.ar j) = W.d ⟨j, hj7⟩ - 7 := by
          rw [ar, pop7_ind1]; simp only [AS, hj7, dite_true]; exact W.hAcard _
        have hdj := hd ⟨j, hj7⟩
        rw [hX i hi, hX j hj7, xr, xr, pop14_ind, ar, ar, pop7_ind, ← ar, ← ar, hAc, hAcj, ar, bt_bitsN _ hj7]
        have hne : (⟨i, hi⟩ : Fin 7) ≠ ⟨j, hj7⟩ := fun e => absurd (congrArg Fin.val e) (by simp; omega)
        have t := W.hSS ⟨i, hi⟩ ⟨j, hj7⟩ hne
        have e1 : W.XS i ∩ W.XS j = W.X ⟨i, hi⟩ ∩ W.X ⟨j, hj7⟩ := by simp only [XS, hi, hj7, dite_true]
        have e2 : W.AS i ∩ W.AS j = W.A ⟨i, hi⟩ ∩ W.A ⟨j, hj7⟩ := by simp only [AS, hi, hj7, dite_true]
        rw [e1, e2]
        simp only [ind7, AS, hi, hj7, dite_true]
        apply ble_true
        by_cases ha : (⟨j, hj7⟩ : Fin 7) ∈ W.A ⟨i, hi⟩
        · rw [if_pos ha] at t; rw [decide_eq_true ha, Bool.cond_true]; exact t
        · rw [if_neg ha] at t; rw [decide_eq_false ha, Bool.cond_false]; simp only [Nat.add_eq] at *; omega

theorem phi_pre (c : Code) {w : Nat} (hw : w < 8) (u : Nat) :
    No7D.Phi ⟨c.a2, c.ax, c.ay, c.a5, c.a6, c.a7, 0, 0, 0, 0, 0, 0, 0⟩ w u = No7D.Phi c w u := by
  unfold No7D.Phi
  rw [if_pos hw, if_pos hw]
  rfl

theorem psi_pre (c : Code) {w : Nat} (hw : w < 8) :
    No7D.Psi ⟨c.a2, c.ax, c.ay, c.a5, c.a6, c.a7, 0, 0, 0, 0, 0, 0, 0⟩ w = No7D.Psi c w := by
  unfold No7D.Psi
  rw [if_pos hw, if_pos hw]

theorem candR_pre (c : Code) (st : Nat → Nat) {k : Nat} (hk : k < 8) :
    ∀ j, j ≤ k → candR (packG ⟨c.a2, c.ax, c.ay, c.a5, c.a6, c.a7, 0, 0, 0, 0, 0, 0, 0⟩) st k j =
      candR (packG c) st k j := by
  have hrow : ∀ w, w < 8 → rowG (packG ⟨c.a2, c.ax, c.ay, c.a5, c.a6, c.a7, 0, 0, 0, 0, 0, 0, 0⟩) w =
      rowG (packG c) w := fun w hw => by
    rw [rowG_packG _ (by omega), rowG_packG _ (by omega)]
    exact bitsN_congr fun u _ => phi_pre c hw u
  have hkB : ∀ w v, w < 8 → v < 8 → kB (packG ⟨c.a2, c.ax, c.ay, c.a5, c.a6, c.a7, 0, 0, 0, 0, 0, 0, 0⟩) w v =
      kB (packG c) w v := fun w v hw hv => by unfold kB; rw [hrow w hw, hrow v hv]
  intro j
  induction j with
  | zero =>
    intro _
    show baseB _ (ordB k) = baseB _ (ordB k)
    unfold baseB
    have hw := ord8 k hk
    rw [psi_packG, psi_packG, bt_bitsN _ (by omega), bt_bitsN _ (by omega), psi_pre c hw]
  | succ j ih =>
    intro hj
    unfold candR
    rw [ih (by omega), hkB _ _ (ord8 k hk) (ord8 j (by omega))]

theorem mem_part (c : Code) (h : c ∈ TGn) : c ∈ part7 c.a2 c.ax c.ay c.a5 c.a6 c.a7 := by
  unfold TGn at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter] at h
  obtain ⟨a2, ha2, ax, hax, ay, hay, a5, ha5, a6, ha6, a7, ha7, iL, hiL, e, he, rfl⟩ := h
  unfold part7
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter]
  exact ⟨iL, hiL, e, he, rfl⟩

theorem forceC_eq (c : Code) (f : Code → Bool) : forceC c f = f c := by
  cases c with
  | mk a2 ax ay a5 a6 a7 iL e0 e1 e2 e3 e4 e5 =>
    cases a2 <;> simp only [forceC, force_eq] <;> rfl

theorem srch_true (h : W.NFn) : ∃ c ∈ TGn, srchG (packG ⟨c.a2, c.ax, c.ay, c.a5, c.a6, c.a7, 0, 0, 0, 0, 0, 0, 0⟩)
    (leafQ (part7 c.a2 c.ax c.ay c.a5 c.a6 c.a7)) 8 0 (fun _ => 0) 7 = true := by
  obtain ⟨c, hc, hB, h2, h3, h4, hi⟩ := h
  obtain ⟨V, hN, hR⟩ := W.swap_nf (c := c) ⟨hB, h2, h3, h4, hi⟩
  refine ⟨c, hc, ?_⟩
  have hU : ∀ k, V.Us (k + 1) = nextU (V.Us k) (V.τ k) := fun _ => rfl
  have h0 : V.Us 0 = 7 := rfl
  rw [← h0]
  refine srchG_complete _ _ V.τ V.Us hU 8 0 (fun j _ hj => ?_) (fun st hst => ?_) _ (fun j hj => absurd hj (Nat.not_lt_zero _))
  · rw [candR_pre c V.τ (by omega) j (Nat.le_refl j)]
    exact V.cond_ok hN hR (by omega)
  · unfold leafQ
    rw [List.any_eq_true]
    refine ⟨c, mem_part c hc, ?_⟩
    rw [forceC_eq, force_eq]
    refine srchG_complete _ _ V.τ V.Us hU 6 8 (fun j _ hj => V.cond_ok hN hR (by omega))
      (fun st' hst' => V.leaf_ok hN st' (by simpa using hst')) st (by simpa using hst)

end Wit

end LeapsInBounds.Proofs.BookRamsey4722.No7
