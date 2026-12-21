module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelCut
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelBound
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverCuts
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LaneConst
import Mathlib.Tactic.Ring

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

open Rows Finset LeapsInBounds.Proofs.BookRamsey4722.Ten LeapsInBounds.Proofs.BookRamseyGen
open LeapsInBounds.Proofs.BookRamsey4722.Ten.Lanes

set_option linter.concreteInstances false

theorem dsum_lt (b : ℕ) (hb : 0 < b) (v : ℕ → ℕ) (n : ℕ) (h : ∀ l < n, v l < b) :
    ∑ l ∈ range n, v l * b ^ l < b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have h1 := ih fun l hl => h l (by omega)
    have h3 : v n * b ^ n ≤ (b - 1) * b ^ n := Nat.mul_le_mul_right _ (by have := h n (by omega); omega)
    have h4 : (b - 1) * b ^ n + b ^ n = b ^ n * b := by
      rw [← Nat.succ_mul, mul_comm, Nat.succ_eq_add_one, Nat.sub_add_cancel hb]
    omega

theorem dsum_digit (b : ℕ) (hb : 0 < b) (v : ℕ → ℕ) (n : ℕ) (h : ∀ l < n, v l < b) {a : ℕ} (ha : a < n) :
    (∑ l ∈ range n, v l * b ^ l) / b ^ a % b = v a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ]
    rcases Nat.lt_or_ge a n with ha' | ha'
    · have hpow : b ^ n = b ^ a * (b * b ^ (n - a - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow, ← mul_assoc, mul_comm (v n), mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos hb),
        Nat.mul_left_comm, Nat.add_mul_mod_self_left]
      exact ih (fun l hl => h l (by omega)) ha'
    · have hle : a = n := by omega
      subst hle
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hb),
        Nat.div_eq_of_lt (dsum_lt b hb v a fun l hl => h l (by omega)), zero_add]
      exact Nat.mod_eq_of_lt (h a (by omega))

def keyOf (e : Fin 10 → ℕ) : ℕ := ∑ i : Fin 10, 3 ^ (i : ℕ) * e i

theorem keyOf_range (e : Fin 10 → ℕ) :
    keyOf e = ∑ l ∈ range 10, (if h : l < 10 then e ⟨l, h⟩ else 0) * 3 ^ l := by
  rw [keyOf, ← Fin.sum_univ_eq_sum_range (fun l => (if h : l < 10 then e ⟨l, h⟩ else 0) * 3 ^ l)]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

theorem keyOf_digit {e : Fin 10 → ℕ} (he : ∀ i, e i ≤ 2) (a : Fin 10) : keyOf e / 3 ^ (a : ℕ) % 3 = e a := by
  rw [keyOf_range, dsum_digit 3 (by decide) _ 10 (fun l hl => by simp [hl]; have := he ⟨l, hl⟩; omega) a.isLt]
  simp

theorem keyOf_lt {e : Fin 10 → ℕ} (he : ∀ i, e i ≤ 2) : keyOf e < 59049 := by
  rw [keyOf_range]
  exact dsum_lt 3 (by decide) _ 10 (fun l hl => by simp [hl]; have := he ⟨l, hl⟩; omega)

def laneVal (c : ℕ) (cf : ℕ → ℕ) (l : ℕ) : ℕ := c + ∑ a ∈ range 10, cf a * (l / 3 ^ a % 3)

def lanesOf (c : ℕ) (cf : ℕ → ℕ) : ℕ :=
  (List.range 10).foldl (fun acc a => bif Nat.beq (cf a) 0 then acc else acc + cf a * DLL.getD a 0) (c * ONESL)

theorem foldl_skip (cf g : ℕ → ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    l.foldl (fun acc a => bif Nat.beq (cf a) 0 then acc else acc + cf a * g a) acc =
      acc + (l.map fun a => cf a * g a).sum
  | [], acc => by simp
  | a :: l, acc => by
    rw [List.foldl_cons, foldl_skip cf g l, List.map_cons, List.sum_cons]
    cases h : Nat.beq (cf a) 0
    · simp only [Bool.cond_false]; ring
    · rw [Nat.beq_eq] at h; simp [h]

theorem sum10_range (f : ℕ → ℕ) : sum10 f = ∑ a ∈ range 10, f a := by
  rw [sum10_eq, Fin.sum_univ_eq_sum_range (fun a => f a)]

theorem pk_sum (s : Finset ℕ) (v : ℕ → ℕ → ℕ) (n : ℕ) :
    ∑ a ∈ s, pk (v a) n = pk (fun l => ∑ a ∈ s, v a l) n := by
  unfold pk; rw [sum_comm]; exact sum_congr rfl fun l _ => by rw [sum_mul]

theorem lanesOf_eq (c : ℕ) (cf : ℕ → ℕ) : lanesOf c cf = pk (laneVal c cf) 59049 := by
  unfold lanesOf laneVal
  rw [foldl_skip, ← sum10.eq_def, sum10_range, ONESL_eq, ones_eq, pk_smul, DLL_eq,
    sum_congr rfl (fun a ha => by
      have hg : ((List.range 10).map (dl 10)).getD a 0 = dl 10 a := by simp [mem_range.1 ha]
      rw [hg, dl_eq (mem_range.1 ha), pk_smul] : ∀ a ∈ range 10,
      cf a * ((List.range 10).map (dl 10)).getD a 0 = pk (fun l => cf a * (l / 3 ^ a % 3)) (3 ^ 10)), pk_sum,
    show (3 : ℕ) ^ 10 = 59049 by norm_num, pk_add]
  simp

theorem laneVal_le (c : ℕ) (cf : ℕ → ℕ) (l : ℕ) : laneVal c cf l ≤ c + 2 * sum10 cf := by
  unfold laneVal; rw [sum10_range, mul_sum]
  have : ∑ a ∈ range 10, cf a * (l / 3 ^ a % 3) ≤ ∑ a ∈ range 10, 2 * cf a :=
    sum_le_sum fun a _ => by have := Nat.mod_lt (l / 3 ^ a) (show 0 < 3 by decide); nlinarith
  omega

def okT (Pc : ℕ) (cp : ℕ → ℕ) (Nc : ℕ) (cn : ℕ → ℕ) : Bool :=
  Nat.ble (Nc + 2 * sum10 cn) Pc && Nat.blt (Pc + 2 * sum10 cp) 65536

def SIGN : ℕ := 32768 * ONESL

def killOf (Pc : ℕ) (cp : ℕ → ℕ) (Nc : ℕ) (cn : ℕ → ℕ) : ℕ :=
  SIGN ^^^ ((lanesOf Pc cp - lanesOf Nc cn) &&& SIGN)

theorem SIGN_bit {l : ℕ} (hl : l < 59049) : SIGN.testBit (16 * l + 15) = true := by
  rw [SIGN, ONESL_eq, ones_eq, pk_smul, pk_bit _ _ (fun _ _ => by simp [LB]) hl]; simp

theorem kill_bit {Pc : ℕ} {cp : ℕ → ℕ} {Nc : ℕ} {cn : ℕ → ℕ} (hok : okT Pc cp Nc cn = true) {l : ℕ}
    (hl : l < 59049) (hk : (killOf Pc cp Nc cn).testBit (16 * l + 15) = true) :
    laneVal Pc cp l < 32768 + laneVal Nc cn l := by
  simp only [okT, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok
  have hP := laneVal_le Pc cp l
  have hN := laneVal_le Nc cn l
  have hPN : ∀ l' < 59049, laneVal Nc cn l' ≤ laneVal Pc cp l' := fun l' _ => by
    have := laneVal_le Nc cn l'; unfold laneVal at *; omega
  rw [killOf, lanesOf_eq, lanesOf_eq, pk_sub _ _ _ hPN, Nat.testBit_xor, Nat.testBit_and, SIGN_bit hl,
    pk_bit _ _ (fun l' _ => by have := laneVal_le Pc cp l'; unfold LB; omega) hl] at hk
  simp only [Bool.and_true, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not] at hk
  omega

def hSum (A : List ℕ) : ℕ := sum10 fun a => pc (am A a)
def cutKill (A : List ℕ) (c : ℕ × ℕ) : ℕ :=
  killOf (32768 + cutP A c.1 c.2) (cutCP c.1 c.2) (cutN A c.1 c.2) (cutCN A c.1)
def cutOK (A : List ℕ) (c : ℕ × ℕ) : Bool :=
  Nat.blt c.1 1024 && okT (32768 + cutP A c.1 c.2) (cutCP c.1 c.2) (cutN A c.1 c.2) (cutCN A c.1)
def cKill (A : List ℕ) : ℕ := killOf (32768 + hSum A) (fun _ => 1) 24 (fun _ => 0)
def cOK (A : List ℕ) : Bool := okT (32768 + hSum A) (fun _ => 1) 24 (fun _ => 0)

def bitMask (surv : List (ℕ × ℕ)) : ℕ := surv.foldl (fun acc s => acc ||| 1 <<< s.1) 0
def survMask (surv : List (ℕ × ℕ)) : ℕ := Lanes.spread 16 (bitMask surv)

def autHOK (A σ : List ℕ) : Bool :=
  all10 fun i => Nat.blt (σ.getD i 0) 10 && all10 fun j => (Nat.beq i j || !Nat.beq (σ.getD i 0) (σ.getD j 0)) &&
    (bit (am A (σ.getD i 0)) (σ.getD j 0) == bit (am A i) j)

def permKey (σ : List ℕ) (l : ℕ) : ℕ := sum10 fun i => 3 ^ i * (l / 3 ^ (σ.getD i 0) % 3)

def keyMask (K : List ℕ) : ℕ := K.foldl (fun acc x => acc ||| 1 <<< (x % 65536)) 0

def baseOK (A : List ℕ) (cuts : List (ℕ × ℕ)) (auts : List (List ℕ)) : Bool :=
  all10 (fun i => Nat.blt (am A i) 1024) && cuts.all (cutOK A) && cOK A && auts.all (autHOK A)

def covOK (A : List ℕ) (cuts : List (ℕ × ℕ)) (surv : List (ℕ × ℕ)) : Bool :=
  Nat.beq (SIGN ^^^ (SIGN &&& (cuts.foldl (fun acc c => acc ||| cutKill A c) (cKill A) ||| survMask surv))) 0

def survOK (surv : List (ℕ × ℕ)) (auts : List (List ℕ)) (K : List ℕ) : Bool :=
  surv.all (fun s => Nat.blt s.2 auts.length && (keyMask K).testBit (permKey (auts.getD s.2 []) s.1))

def labelChk (A : List ℕ) (cuts : List (ℕ × ℕ)) (surv : List (ℕ × ℕ)) (auts : List (List ℕ))
    (K : List ℕ) : Bool :=
  (baseOK A cuts auts && covOK A cuts surv) && survOK surv auts K

theorem foldl_or_bit' {α : Type} (f : α → ℕ) (b : ℕ) :
    ∀ (l : List α) (init : ℕ), (l.foldl (fun acc x => acc ||| f x) init).testBit b = true →
      init.testBit b = true ∨ ∃ x ∈ l, (f x).testBit b = true
  | [], init, h => Or.inl h
  | x :: l, init, h => by
    rcases foldl_or_bit' f b l _ h with h1 | ⟨y, hy, hf⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨x, List.mem_cons_self .., h1⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hf⟩

theorem survMask_bit {surv : List (ℕ × ℕ)} {l : ℕ} (hl : l < 59049) (h : (survMask surv).testBit (16 * l + 15) = true) :
    ∃ s ∈ surv, s.1 = l := by
  rw [survMask, Lanes.spread_bit 16 _ (by omega)] at h
  rcases foldl_or_bit' (fun s : ℕ × ℕ => 1 <<< s.1) _ surv 0 h with h0 | ⟨s, hs, hb⟩
  · simp at h0
  · refine ⟨s, hs, ?_⟩
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨h1, h2⟩ := hb
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2
    omega

theorem keyMask_bit {K : List ℕ} {p : ℕ} (h : (keyMask K).testBit p = true) : ∃ x ∈ K, x % 65536 = p := by
  rcases foldl_or_bit' (fun x : ℕ => 1 <<< (x % 65536)) _ K 0 h with h0 | ⟨x, hx, hb⟩
  · simp at h0
  · refine ⟨x, hx, ?_⟩
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨h1, h2⟩ := hb
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h2
    omega

theorem autHOK_sound {A σ : List ℕ} (h : autHOK A σ = true) :
    let τ : Fin 10 → Fin 10 := fun i => ⟨σ.getD i 0 % 10, Nat.mod_lt _ (by decide)⟩
    (∀ i : Fin 10, (τ i : ℕ) = σ.getD i 0) ∧ Function.Bijective τ ∧
      ∀ i j : Fin 10, (am A (τ i)).testBit (τ j) = (am A i).testBit j := by
  intro τ
  have hA := (all10_iff _).1 h
  have hpart : ∀ i < 10, σ.getD i 0 < 10 ∧ ∀ j < 10, (i = j ∨ σ.getD i 0 ≠ σ.getD j 0) ∧
      (am A (σ.getD i 0)).testBit (σ.getD j 0) = (am A i).testBit j := by
    intro i hi
    have := hA i hi
    simp only [Bool.and_eq_true, Nat.blt_eq, all10_iff, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq,
      beq_iff_eq, bit_eq] at this
    refine ⟨this.1, fun j hj => ⟨?_, (this.2 j hj).2⟩⟩
    rcases (this.2 j hj).1 with h4 | h4
    · exact Or.inl h4
    · exact Or.inr (Nat.ne_of_beq_eq_false h4)
  have hτ : ∀ i : Fin 10, (τ i : ℕ) = σ.getD i 0 := fun i => Nat.mod_eq_of_lt (hpart i i.isLt).1
  refine ⟨hτ, Finite.injective_iff_bijective.mp fun i j hij => ?_, fun i j => ?_⟩
  · have hv : σ.getD i 0 = σ.getD j 0 := by rw [← hτ i, ← hτ j, hij]
    rcases ((hpart i i.isLt).2 j j.isLt).1 with h | h
    · exact Fin.ext h
    · exact absurd hv h
  · rw [hτ i, hτ j]; exact ((hpart i i.isLt).2 j j.isLt).2

theorem laneVal_key {e : Fin 10 → ℕ} (he : ∀ i, e i ≤ 2) (c : ℕ) (cf : ℕ → ℕ) :
    laneVal c cf (keyOf e) = c + ∑ a : Fin 10, cf a * e a := by
  unfold laneVal
  rw [← Fin.sum_univ_eq_sum_range (fun a => cf a * (keyOf e / 3 ^ a % 3))]
  exact congrArg _ (sum_congr rfl fun a _ => by rw [keyOf_digit he a])

theorem permKey_key {e : Fin 10 → ℕ} (he : ∀ i, e i ≤ 2) {σ : List ℕ} (τ : Fin 10 → Fin 10)
    (hτ : ∀ i : Fin 10, (τ i : ℕ) = σ.getD i 0) : permKey σ (keyOf e) = keyOf (fun i => e (τ i)) := by
  rw [permKey, sum10_eq]
  conv_rhs => rw [keyOf]
  exact sum_congr rfl fun i _ => by rw [← hτ i, keyOf_digit he (τ i)]

variable {A : List ℕ} {cuts surv : List (ℕ × ℕ)} {auts : List (List ℕ)} {K : List ℕ}

theorem labelChk_sound (h : labelChk A cuts surv auts K = true) {e : Fin 10 → ℕ} (he : ∀ i, e i ≤ 2)
    (hs : ∀ J k : ℕ, J < 1024 → 0 ≤ ∑ p ∈ (setOf J : Finset (Fin 10)).offDiag, (instA A e).B p.1 p.2 -
      2 * (k : ℤ) * ∑ a ∈ (setOf J : Finset (Fin 10)), (instA A e).c a + 11 * k * (k + 1))
    (hC : ∑ i, (instA A e).c i ≤ 66) :
    ∃ τ : Fin 10 → Fin 10, Function.Bijective τ ∧ (∀ i j : Fin 10, (am A (τ i)).testBit (τ j) = (am A i).testBit j) ∧
      ∃ x ∈ K, x % 65536 = keyOf (fun i => e (τ i)) := by
  simp only [labelChk, baseOK, covOK, survOK, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨hA, hcuts⟩, hc⟩, hauts⟩, hcov⟩, hsurv⟩ := h
  have hA' : ∀ i : Fin 10, am A i < 1024 := fun i => by
    have := (all10_iff _).1 hA i i.isLt; simpa [Nat.blt_eq] using this
  set l := keyOf e
  have hl : l < 59049 := keyOf_lt he

  have hU : (cuts.foldl (fun acc c => acc ||| cutKill A c) (cKill A) ||| survMask surv).testBit (16 * l + 15) = true := by
    have h1 := congrArg (fun x => x.testBit (16 * l + 15)) hcov
    simp only [Nat.testBit_xor, Nat.testBit_and, SIGN_bit hl, Nat.zero_testBit, Bool.true_and,
      Bool.true_xor, Bool.not_eq_false'] at h1
    exact h1
  rw [Nat.testBit_or, Bool.or_eq_true] at hU
  rcases hU with hU | hU
  · exfalso
    rcases foldl_or_bit' (cutKill A) _ cuts (cKill A) hU with hk | ⟨c, hcm, hk⟩
    ·
      have := kill_bit hc hl hk
      rw [laneVal_key he, laneVal_key he] at this
      simp only [one_mul, zero_mul, sum_const_zero, add_zero] at this
      have hh : ((hSum A : ℕ) : ℤ) = ∑ i : Fin 10, (((instA A e).H i).card : ℤ) := by
        rw [hSum, sum10_eq, Nat.cast_sum]; exact sum_congr rfl fun i _ => by rw [card_H_am (hA' i)]
      have hcs : ∑ i, (instA A e).c i = ∑ i : Fin 10, (9 - (e i : ℤ) - ((instA A e).H i).card) :=
        sum_congr rfl fun i _ => by
          simp only [Inst.c, Inst.h, Inst.d, instA, inst0]; have := he i; push_cast [show e i ≤ 10 by omega]; ring
      rw [hcs, sum_sub_distrib, sum_sub_distrib] at hC
      have hz := (Nat.cast_lt (α := ℤ)).2 this
      push_cast at hz
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hC
      push_cast at hC
      linarith
    ·
      have hok := hcuts c hcm
      simp only [cutOK, Bool.and_eq_true, Nat.blt_eq] at hok
      have := kill_bit hok.2 hl hk
      rw [laneVal_key he, laneVal_key he] at this
      have key := cut_val hA' he c.1 c.2 hok.1
      have h0 := hs c.1 c.2 hok.1
      have hz := (Nat.cast_lt (α := ℤ)).2 this
      push_cast at hz
      linarith
  · obtain ⟨s, hsm, hsl⟩ := survMask_bit hl hU
    have hs2 := hsurv s hsm
    obtain ⟨hlen, hmem⟩ := hs2
    rw [Nat.blt_eq] at hlen
    have hgm : auts.getD s.2 [] ∈ auts := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]; exact List.getElem_mem hlen
    obtain ⟨hτv, hbij, hpres⟩ := autHOK_sound (hauts _ hgm)
    obtain ⟨x, hx, hxk⟩ := keyMask_bit hmem
    refine ⟨_, hbij, hpres, x, hx, ?_⟩
    rw [hxk, hsl, permKey_key he _ hτv]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
