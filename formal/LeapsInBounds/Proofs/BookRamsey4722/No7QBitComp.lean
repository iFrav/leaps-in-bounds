module

public import LeapsInBounds.Proofs.BookRamsey4722.No7QBit

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No7D

theorem bt_eq (x i : Nat) : bt x i = x.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  show Nat.beq ((x >>> i) &&& 1) 1 = _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> rw [h] <;> rfl

theorem bt_land (a b i : Nat) : bt (Nat.land a b) i = (bt a i && bt b i) := by
  simp only [bt_eq]; exact Nat.testBit_and a b i

theorem bt_lor (a b i : Nat) : bt (Nat.lor a b) i = (bt a i || bt b i) := by
  simp only [bt_eq]; exact Nat.testBit_or a b i

theorem bt_xor (a b i : Nat) : bt (Nat.xor a b) i = (bt a i ^^ bt b i) := by
  simp only [bt_eq]; exact Nat.testBit_xor a b i

theorem bt_shiftLeft (h s i : Nat) : bt (Nat.shiftLeft h s) i = (decide (i ≥ s) && bt h (i - s)) := by
  simp only [bt_eq]; exact Nat.testBit_shiftLeft h

theorem bt_shiftRight (x s i : Nat) : bt (Nat.shiftRight x s) i = bt x (s + i) := by
  simp only [bt_eq]; exact Nat.testBit_shiftRight x

theorem bt_high {x n j : Nat} (h : x < 2 ^ n) (hj : n ≤ j) : bt x j = false := by
  rw [bt_eq]; exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hj))

theorem eq_of_bt {x y : Nat} (h : ∀ i, bt x i = bt y i) : x = y :=
  Nat.eq_of_testBit_eq fun i => by rw [← bt_eq, ← bt_eq, h]

theorem bt_zero (i : Nat) : bt 0 i = false := bt_high (n := 0) (by decide) (Nat.zero_le _)

theorem beq_self (a : Nat) : Nat.beq a a = true := by
  cases e : Nat.beq a a
  · exact absurd rfl (Nat.ne_of_beq_eq_false e)
  · rfl

theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem blt_true {a b : Nat} (h : a < b) : Nat.blt a b = true := by rw [Nat.blt_eq]; exact h

theorem blt_false {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false := by
  cases e : Nat.blt a b
  · rfl
  · rw [Nat.blt_eq] at e; exact absurd e h

theorem upd_lt {st τ : Nat → Nat} {k : Nat} (h : ∀ j, j < k → st j = τ j) : ∀ j, j < k + 1 → upd st k (τ k) j = τ j := by
  intro j hj
  unfold upd
  by_cases e : j = k
  · subst e; rw [beq_self]; rfl
  · rw [beq_false e]; exact h j (by omega)

theorem hp_lt {f : Nat → Nat} {B : Nat} (hf : ∀ k, f k < B) : ∀ n i, hp f B n i < B ^ n
  | 0, _ => by show 0 < 1; decide
  | n + 1, i => by
    have h1 := hp_lt hf n (i + 1)
    have h2 := hf i
    show f i + B * hp f B n (i + 1) < B ^ (n + 1)
    rw [Nat.pow_succ']
    calc f i + B * hp f B n (i + 1) < B + B * hp f B n (i + 1) := by omega
      _ = B * (hp f B n (i + 1) + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ B * B ^ n := Nat.mul_le_mul_left _ h1

theorem lnB_hp {f : Nat → Nat} {B : Nat} (hB : 0 < B) (hf : ∀ k, f k < B) :
    ∀ n i j, j < n → lnB (hp f B n i) B j = f (i + j)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, 0, _ => by
    show (f i + B * hp f B n (i + 1)) / B ^ 0 % B = f (i + 0)
    rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf i), Nat.add_zero]
  | n + 1, i, j + 1, h => by
    have e : (f i + B * hp f B n (i + 1)) / B = hp f B n (i + 1) := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hf i), Nat.zero_add]
    have ih := lnB_hp hB hf n (i + 1) j (by omega)
    show (f i + B * hp f B n (i + 1)) / B ^ (j + 1) % B = f (i + (j + 1))
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, e]
    unfold lnB at ih
    rw [show Nat.mod (Nat.div (hp f B n (i + 1)) (Nat.pow B j)) B = hp f B n (i + 1) / B ^ j % B from rfl] at ih
    rw [ih, show i + 1 + j = i + (j + 1) by omega]

theorem cond_lt2 (b : Bool) : cond b 1 0 < 2 := by cases b <;> decide

theorem bitsN_lt (f : Nat → Bool) (n : Nat) : bitsN f n < 2 ^ n := hp_lt (fun k => cond_lt2 (f k)) n 0

theorem bt_bitsN (f : Nat → Bool) {n u : Nat} (h : u < n) : bt (bitsN f n) u = f u := by
  rw [bt_eq, Nat.testBit_eq_decide_div_mod_eq]
  have e := lnB_hp (f := fun u => cond (f u) 1 0) (B := 2) (by decide) (fun k => cond_lt2 (f k)) n 0 u h
  unfold lnB at e
  rw [show Nat.mod (Nat.div (hp (fun u => cond (f u) 1 0) 2 n 0) (Nat.pow 2 u)) 2 =
    hp (fun u => cond (f u) 1 0) 2 n 0 / 2 ^ u % 2 from rfl, Nat.zero_add] at e
  unfold bitsN
  rw [e]
  cases f u <;> rfl

theorem bitsN_congr {f g : Nat → Bool} {n : Nat} (h : ∀ u, u < n → f u = g u) : bitsN f n = bitsN g n :=
  eq_of_bt fun i => by
    by_cases hi : i < n
    · rw [bt_bitsN _ hi, bt_bitsN _ hi, h i hi]
    · rw [bt_high (bitsN_lt f n) (by omega), bt_high (bitsN_lt g n) (by omega)]

theorem bitsN14 (f : Nat → Bool) : bitsN f 14 < 16384 := Nat.lt_of_lt_of_eq (bitsN_lt f 14) (by decide)

theorem packG_digit (c : Code) (k : Nat) :
    (cond (Nat.blt k 14) (bitsN (Phi c k) 14) (bitsN (Psi c) 14)) < 16384 := by
  cases Nat.blt k 14
  · rw [Bool.cond_false]; exact bitsN14 _
  · rw [Bool.cond_true]; exact bitsN14 _

theorem rowG_packG (c : Code) {w : Nat} (hw : w < 14) : rowG (packG c) w = bitsN (Phi c w) 14 := by
  unfold rowG packG
  rw [lnB_hp (by decide) (packG_digit c) 15 0 w (by omega), Nat.zero_add]
  rw [blt_true hw, Bool.cond_true]

theorem psi_packG (c : Code) : lnB (packG c) 16384 14 = bitsN (Psi c) 14 := by
  unfold packG
  rw [lnB_hp (by decide) (packG_digit c) 15 0 14 (by omega), Nat.zero_add, blt_false (by decide), Bool.cond_false]

theorem pop7_eq : ∀ x, x < 128 → pop7 x = (bt x 0).toNat + (bt x 1).toNat + (bt x 2).toNat + (bt x 3).toNat +
    (bt x 4).toNat + (bt x 5).toNat + (bt x 6).toNat := by decide +kernel

theorem bt127 : ∀ u, u < 7 → bt 127 u = true := by decide

theorem pop14_eq {x : Nat} (hx : x < 16384) : pop14 x = (bt x 0).toNat + (bt x 1).toNat + (bt x 2).toNat +
    (bt x 3).toNat + (bt x 4).toNat + (bt x 5).toNat + (bt x 6).toNat + (bt x 7).toNat + (bt x 8).toNat +
    (bt x 9).toNat + (bt x 10).toNat + (bt x 11).toNat + (bt x 12).toNat + (bt x 13).toNat := by
  have h1 : Nat.land x 127 < 128 := Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)
  have h2 : Nat.shiftRight x 7 < 128 := by
    show x >>> 7 < 128
    rw [Nat.shiftRight_eq_div_pow]; exact (Nat.div_lt_iff_lt_mul (by decide)).2 hx
  have e : pop14 x = pop7 (Nat.land x 127) + pop7 (Nat.shiftRight x 7) := rfl
  rw [e, pop7_eq _ h1, pop7_eq _ h2]
  simp only [bt_land, bt_shiftRight, bt127 0 (by decide), bt127 1 (by decide), bt127 2 (by decide),
    bt127 3 (by decide), bt127 4 (by decide), bt127 5 (by decide), bt127 6 (by decide), Bool.and_true, Nat.reduceAdd]
  omega

def tIdxGo (m : Nat) : Nat → Nat
  | 0 => 35
  | n + 1 => cond (Nat.beq (tri (34 - n)) m) (34 - n) (tIdxGo m n)

def tIdx (m : Nat) : Nat := tIdxGo m 35

theorem tri_tab : ∀ t, t < 35 → tri t < 128 ∧ pop7 (tri t) = 3 := by decide +kernel

theorem tIdx_tab : ∀ m, m < 128 → pop7 m = 3 → tIdx m < 35 ∧ tri (tIdx m) = m := by decide +kernel

theorem sset_tab : ∀ t, t < 35 → ∀ t', t' < 35 → ∀ s, s < 4 →
    bt (sset t' s) t = Nat.beq (pop7 (Nat.land (tri t) (tri t'))) s := by decide +kernel

theorem base_tab : ∀ t, t < 35 → bt B1 t = bt (tri t) 0 ∧ bt (Nat.xor FULL35 B1) t = !bt (tri t) 0 ∧
    bt FULL35 t = true ∧ bt 1 t = Nat.beq t 0 ∧ bt 128 t = Nat.beq t 7 ∧ bt 0x40000000 t = Nat.beq t 30 := by
  decide +kernel

theorem page_tab : tri 0 = 7 ∧ tri 7 = 25 ∧ tri 30 = 97 := by decide

theorem alw_tab : ∀ U, U < 8 → ∀ t, t < 35 → bt (ln ALW 35 U) t =
    allN (fun a => !(bt U a && bt (tri t) (2 * a + 2) && !bt (tri t) (2 * a + 1))) 3 := by decide +kernel

theorem nextU_tab : ∀ U, U < 8 → ∀ t, t < 35 → nextU U t < 8 ∧
    allN (fun a => bt (nextU U t) a == (bt U a && (bt (tri t) (2 * a + 1) == bt (tri t) (2 * a + 2)))) 3 = true := by
  decide +kernel

theorem ord_tab : ∀ k, k < 14 → ordB k < 14 ∧ posB (ordB k) = k := by decide
theorem pos_tab : ∀ w, w < 14 → posB w < 14 ∧ ordB (posB w) = w := by decide
theorem ord8 : ∀ k, k < 8 → ordB k < 8 := by decide

theorem ord_inj {j k : Nat} (hj : j < 14) (hk : k < 14) (h : ordB j = ordB k) : j = k := by
  rw [← (ord_tab j hj).2, ← (ord_tab k hk).2, h]

theorem anyBit_of {x : Nat} {f : Nat → Bool} {t : Nat} (hx : bt x t = true) (hf : f t = true) :
    ∀ n, t < n → anyBit x f n = true
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    unfold anyBit
    by_cases e : t = n
    · subst e; rw [hx, hf]; rfl
    · rw [anyBit_of hx hf n (by omega), Bool.or_true]

theorem anyN_of {f : Nat → Bool} {h : Nat} (hf : f h = true) : ∀ n, h < n → anyN f n = true
  | 0, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, hn => by
    unfold anyN
    by_cases e : h = n
    · subst e; rw [hf]; rfl
    · rw [anyN_of hf n (by omega), Bool.or_true]

theorem allN_iff {f : Nat → Bool} : ∀ n, allN f n = true ↔ ∀ i, i < n → f i = true
  | 0 => by simp [allN]
  | n + 1 => by
    unfold allN
    rw [Bool.and_eq_true, allN_iff n]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases e : i = n
      · subst e; exact h1
      · exact h2 i (by omega)
    · intro h; exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

theorem allN_succ (f : Nat → Bool) (n : Nat) : allN f (n + 1) = (f n && allN f n) := rfl

theorem allN_congr {f g : Nat → Bool} (n : Nat) (h : ∀ i, i < n → f i = g i) : allN f n = allN g n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold allN; rw [h n (by omega), ih fun i hi => h i (by omega)]

theorem candR_congr (G : Nat) {st st' : Nat → Nat} (k : Nat) :
    ∀ j, (∀ j', j' < j → st j' = st' j') → candR G st k j = candR G st' k j
  | 0, _ => rfl
  | j + 1, h => by
    unfold candR
    rw [candR_congr G k j fun j' hj' => h j' (by omega), h j (by omega)]

theorem candR_bt (G : Nat) (st : Nat → Nat) (k t : Nat) : ∀ j, bt (candR G st k j) t =
    (bt (baseB G (ordB k)) t && allN (fun j' => bt (sset (st j') (kB G (ordB k) (ordB j'))) t) j)
  | 0 => by simp [candR, allN]
  | j + 1 => by
    unfold candR
    rw [bt_land, candR_bt G st k t j, allN_succ]
    cases bt (baseB G (ordB k)) t <;> cases bt (sset (st j) (kB G (ordB k) (ordB j))) t <;>
      cases allN (fun j' => bt (sset (st j') (kB G (ordB k) (ordB j'))) t) j <;> rfl

theorem srchG_complete (G : Nat) (leaf : (Nat → Nat) → Nat → Bool) (τ Us : Nat → Nat)
    (hU : ∀ k, Us (k + 1) = nextU (Us k) (τ k)) :
    ∀ n k, (∀ j, k ≤ j → j < k + n →
      τ j < 35 ∧ bt (Nat.land (candR G τ j j) (ln ALW 35 (Us j))) (τ j) = true) →
    (∀ st : Nat → Nat, (∀ j, j < k + n → st j = τ j) → leaf st (Us (k + n)) = true) →
    ∀ st : Nat → Nat, (∀ j, j < k → st j = τ j) → srchG G leaf n k st (Us k) = true
  | 0, k, _, hleaf, st, hst => by
    show leaf st (Us k) = true
    exact hleaf st (by simpa using hst)
  | n + 1, k, hc, hleaf, st, hst => by
    obtain ⟨hlt, hbt⟩ := hc k (Nat.le_refl k) (by omega)
    unfold srchG
    refine anyBit_of (t := τ k) ?_ ?_ 35 hlt
    · rw [candR_congr G k k hst]; exact hbt
    · rw [force_eq, ← hU]
      refine srchG_complete G leaf τ Us hU n (k + 1)
        (fun j (h1 : k + 1 ≤ j) (h2 : j < k + 1 + n) => hc j (by omega) (by omega))
        (fun st' (h : ∀ j, j < k + 1 + n → st' j = τ j) => by
          rw [show k + 1 + n = k + (n + 1) by omega] at h ⊢; exact hleaf st' h) _ (upd_lt hst)

theorem okSS_congr (X : Nat → Nat) {A A' : Nat → Nat} (i a : Nat) (h : ∀ j, j < i → A j = A' j) :
    okSS X A i a = okSS X A' i a := by
  unfold okSS
  exact allN_congr i fun j hj => by rw [h j hj]

theorem low_high {A Aτ : Nat → Nat} {i : Nat} (hi : i < 7) (hlt : Aτ i < 128)
    (hsym : ∀ j, j < i → bt (Aτ i) j = bt (Aτ j) i) (hirr : bt (Aτ i) i = false) (hA : ∀ j, j < i → A j = Aτ j) :
    Nat.lor (lowP A i) (Nat.shiftLeft (Nat.shiftRight (Aτ i) (i + 1)) (i + 1)) = Aτ i := by
  have hlt' : Aτ i < 2 ^ 7 := Nat.lt_of_lt_of_eq hlt (by decide)
  apply eq_of_bt
  intro b
  rw [bt_lor, bt_shiftLeft, bt_shiftRight]
  unfold lowP
  by_cases hb : b < 7
  · rw [bt_bitsN _ hb]
    rcases Nat.lt_trichotomy b i with h | h | h
    · rw [blt_true h, decide_eq_false (show ¬ b ≥ i + 1 by omega), hA b h, ← hsym b h]
      cases bt (Aτ i) b <;> rfl
    · subst h
      rw [blt_false (Nat.lt_irrefl b), decide_eq_false (show ¬ b ≥ b + 1 by omega), hirr]; rfl
    · rw [blt_false (show ¬ b < i by omega), decide_eq_true (show b ≥ i + 1 by omega),
        show i + 1 + (b - (i + 1)) = b by omega]
      cases bt (Aτ i) b <;> rfl
  · rw [bt_high (bitsN_lt _ 7) (by omega), bt_high hlt' (show 7 ≤ i + 1 + (b - (i + 1)) by omega),
      bt_high hlt' (show 7 ≤ b by omega)]
    cases decide (b ≥ i + 1) <;> rfl

theorem high_lt {x i : Nat} (hi : i < 7) (hx : x < 128) : Nat.shiftRight x (i + 1) < Nat.shiftLeft 1 (6 - i) := by
  show x >>> (i + 1) < 1 <<< (6 - i)
  rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
    show 6 - i + (i + 1) = 7 by omega]
  exact hx

theorem srchH_complete (G : Nat) (M X Aτ : Nat → Nat) (hlt : ∀ i, i < 7 → Aτ i < 128)
    (hsym : ∀ i, i < 7 → ∀ j, j < 7 → bt (Aτ i) j = bt (Aτ j) i) (hirr : ∀ i, i < 7 → bt (Aτ i) i = false)
    (hok : ∀ i, i < 7 → (Nat.ble (pop7 (Aτ i)) 3 && okST G M X i (Aτ i) && okSS X Aτ i (Aτ i)) = true) :
    ∀ n i (A : Nat → Nat), i + n = 7 → (∀ j, j < i → A j = Aτ j) → srchH G M X n i A = true
  | 0, _, _, _, _ => rfl
  | n + 1, i, A, hn, hA => by
    have hi : i < 7 := by omega
    unfold srchH
    refine anyN_of (h := Nat.shiftRight (Aτ i) (i + 1)) ?_ _ (high_lt hi (hlt i hi))
    rw [force_eq, low_high hi (hlt i hi) (fun j hj => hsym i hi j (by omega)) (hirr i hi) hA]
    have h1 := hok i hi
    rw [okSS_congr X i (Aτ i) (A := A) (A' := Aτ) hA, h1, Bool.true_and]
    exact srchH_complete G M X Aτ hlt hsym hirr hok n (i + 1) _ (by omega) (upd_lt hA)

end LeapsInBounds.Proofs.BookRamsey4722.No7D
