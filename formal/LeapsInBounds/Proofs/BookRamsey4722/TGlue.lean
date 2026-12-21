module

public import LeapsInBounds.Proofs.BookRamsey4722.ProfileData
public import LeapsInBounds.Proofs.BookRamsey4722.Compose
public import LeapsInBounds.Proofs.BookRamsey4722.Extremal

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.TGlue

open LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.Proofs.BookRamsey4722.Gen Finset

set_option linter.concreteInstances false

theorem fldN_div (x v : ℕ) : fldN x v = x / 16 ^ v % 16 := by
  unfold fldN; rw [Nat.shiftRight_eq_div_pow, pow_mul]; norm_num

theorem low_lt (n : ℕ → ℕ) (hn : ∀ s, n s < 16) : ∀ t, ∑ s ∈ range t, n s * 16 ^ s < 16 ^ t := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, pow_succ]
    have := hn t
    generalize 16 ^ t = P at *
    nlinarith

theorem fldN_keyOf (n : ℕ → ℕ) (hn : ∀ s, n s < 16) (t : ℕ) (ht : t < 12) : fldN (keyOf n) t = n t := by
  obtain ⟨B, hB⟩ : 16 ^ (t + 1) ∣ ∑ s ∈ Ico (t + 1) 12, n s * 16 ^ s :=
    dvd_sum fun s hs => Dvd.dvd.mul_left (pow_dvd_pow 16 (mem_Ico.1 hs).1) _
  have hsplit : keyOf n = ∑ s ∈ range t, n s * 16 ^ s + 16 ^ t * (n t + 16 * B) := by
    rw [keyOf, ← sum_range_add_sum_Ico _ (show t ≤ 12 by omega), sum_eq_sum_Ico_succ_bot (by omega), hB, pow_succ]
    ring
  have hlow := low_lt n hn t
  rw [fldN_div, hsplit, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add]
  have := hn t
  omega

theorem mono_le_iff {n : ℕ} (f : Fin n → ℕ) (hf : Monotone f) (v : Fin n) (t : ℕ) :
    f v ≤ t ↔ v.val < (univ.filter fun w => f w ≤ t).card := by
  constructor
  · intro h
    have hsub : Iic v ⊆ univ.filter fun w => f w ≤ t := fun w hw => by
      simp only [mem_Iic] at hw; simp only [mem_filter, mem_univ, true_and]; exact (hf hw).trans h
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hc
    have hsub : (univ.filter fun w => f w ≤ t) ⊆ Iio v := fun w hw => by
      simp only [mem_filter, mem_univ, true_and] at hw
      rw [mem_Iio]
      by_contra hvw
      exact hc ((hf (not_lt.1 hvw)).trans hw)
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

theorem card_le_sum {n : ℕ} (f : Fin n → ℕ) (t : ℕ) :
    (univ.filter fun w => f w ≤ t).card = ∑ s ∈ range (t + 1), (univ.filter fun w => f w = s).card := by
  rw [card_eq_sum_card_fiberwise (s := univ.filter fun w => f w ≤ t) (f := f) (t := range (t + 1)) fun x hx =>
    mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hx).2)]
  refine sum_congr rfl fun s hs => ?_
  rw [filter_filter]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_range] at hs ⊢
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

theorem mono_eq {n : ℕ} (f g : Fin n → ℕ) (hf : Monotone f) (hg : Monotone g)
    (h : ∀ s, (univ.filter fun w => f w = s).card = (univ.filter fun w => g w = s).card) : f = g := by
  have hc : ∀ t, (univ.filter fun w => f w ≤ t).card = (univ.filter fun w => g w ≤ t).card := fun t => by
    rw [card_le_sum, card_le_sum]; exact sum_congr rfl fun s _ => h s
  funext v
  apply le_antisymm
  · rw [mono_le_iff f hf, hc]; exact (mono_le_iff g hg v _).1 le_rfl
  · rw [mono_le_iff g hg, ← hc]; exact (mono_le_iff f hf v _).1 le_rfl

theorem exists_sorted (S : Finset (Fin 22)) (hS : S.card = 10) (τ : Fin 22 → ℕ) :
    ∃ e : Fin 10 → Fin 22, Function.Injective e ∧ (∀ v, e v ∈ S) ∧ (∀ x ∈ S, ∃ v, e v = x) ∧
      Monotone fun v => τ (e v) := by
  let k : Fin 22 → ℕ := fun x => τ x * 22 + x.val
  have hk : ∀ x y, k x = k y → x = y := fun x y h => by
    ext; have hx := x.isLt; have hy := y.isLt; simp only [k] at h; omega
  have hcard : (S.image k).card = 10 := by rw [card_image_of_injOn fun x _ y _ h => hk x y h, hS]
  let g := (S.image k).orderEmbOfFin hcard
  let e : Fin 10 → Fin 22 := fun v => ⟨g v % 22, Nat.mod_lt _ (by norm_num)⟩
  have hge : ∀ v, ∃ x ∈ S, k x = g v ∧ x = e v := fun v => by
    obtain ⟨x, hx, hxk⟩ := mem_image.1 (orderEmbOfFin_mem (S.image k) hcard v)
    refine ⟨x, hx, hxk, ?_⟩
    have := x.isLt
    ext
    show x.val = g v % 22
    rw [← hxk]
    simp only [k]
    omega
  have hke : ∀ v, k (e v) = g v := fun v => by
    obtain ⟨x, -, hxk, rfl⟩ := hge v; exact hxk
  refine ⟨e, fun v w h => g.injective (by rw [← hke, ← hke, h]), fun v => ?_, fun x hx => ?_, fun v w hvw => ?_⟩
  · obtain ⟨x, hx, -, rfl⟩ := hge v; exact hx
  · have : k x ∈ Set.range g := by
      rw [range_orderEmbOfFin]; exact mem_coe.2 (mem_image_of_mem k hx)
    obtain ⟨v, hv⟩ := this
    exact ⟨v, hk _ _ (by rw [hke, hv])⟩
  · have h1 : τ (e v) = g v / 22 := by rw [← hke]; simp only [k]; have := (e v).isLt; omega
    have h2 : τ (e w) = g w / 22 := by rw [← hke]; simp only [k]; have := (e w).isLt; omega
    simp only [h1, h2]
    exact Nat.div_le_div_right (g.monotone hvw)

def typesK (key : ℕ) : List ℕ := (List.range 12).flatMap fun t => List.replicate (fldN key t) t

def packL : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 16 * packL l

def pD (key : ℕ) : ℕ := packL ((typesK key).map dT)
def pH (key : ℕ) : ℕ := packL ((typesK key).map hT)
def pC (key : ℕ) : ℕ := packL ((typesK key).map cT)

def tyP (dP hP v : ℕ) : ℕ := 4 * (fldN dP v - 8) + fldN hP v

def cntP (dP hP s : ℕ) : ℕ := sumN (fun v => if tyP dP hP v = s then 1 else 0) 10

def packOK (key : ℕ) : Bool :=
  allN (fun v => Nat.ble 8 (fldN (pD key) v) && Nat.ble (fldN (pD key) v) 10 && Nat.ble (fldN (pH key) v) 3 &&
    Nat.beq (fldN (pC key) v + 1 + fldN (pH key) v) (fldN (pD key) v)) 10 &&
  allN (fun v => Nat.ble (tyP (pD key) (pH key) v) (tyP (pD key) (pH key) (v + 1))) 9 &&
  allN (fun s => Nat.beq (cntP (pD key) (pH key) s) (fldN key s)) 12

theorem packOK_all : P552.all packOK = true := by decide +kernel

theorem packOK_of_mem {key : ℕ} (hk : key ∈ P552) : packOK key = true := List.all_eq_true.1 packOK_all key hk

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

theorem card_N (u : Fin 22) (hu : degR G u = 10) : (univ.filter (G.Adj u ·)).card = 10 := by
  have := degree_card G u
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter] at this
  omega

theorem profN_lt (u : Fin 22) (hu : degR G u = 10) (t : ℕ) : profN G u t < 16 := by
  have : profN G u t ≤ 10 := by
    rw [← card_N u hu, profN, ← filter_filter]; exact card_filter_le _ _
  omega

theorem sorted_labelling (hG : Valid G) (hdeg : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) (u : Fin 22)
    (hu : degR G u = 10) (hk : keyOf (profN G u) ∈ P552) :
    ∃ e : Fin 10 → Fin 22, Function.Injective e ∧ (∀ v, G.Adj u (e v)) ∧ (∀ w, G.Adj u w → ∃ v, e v = w) ∧
      (∀ v : Fin 10, (fldN (pD (keyOf (profN G u))) v : ℤ) = degR G (e v)) ∧
      (∀ v : Fin 10, (fldN (pH (keyOf (profN G u))) v : ℤ) = hS G u (e v)) ∧
      (∀ v : Fin 10, (fldN (pC (keyOf (profN G u))) v : ℤ) = degR G (e v) - 1 - hS G u (e v)) ∧
      (∀ v : Fin 10, 8 ≤ fldN (pD (keyOf (profN G u))) v ∧ fldN (pD (keyOf (profN G u))) v ≤ 10) := by
  set key := keyOf (profN G u) with hkey
  have hok := packOK_of_mem hk
  simp only [packOK, Bool.and_eq_true, allN_iff, Nat.ble_eq, Nat.beq_eq] at hok
  obtain ⟨⟨hrow, hmono⟩, hcnt⟩ := hok
  obtain ⟨e, hinj, hSm, hsurj', hmon⟩ := exists_sorted _ (card_N u hu) (rootTyp G u)
  have he : ∀ v, G.Adj u (e v) := fun v => by simpa using hSm v
  have hsurj : ∀ w, G.Adj u w → ∃ v, e v = w := fun w hw => hsurj' w (by simpa using hw)

  let g : Fin 10 → ℕ := fun v => tyP (pD key) (pH key) v
  have hgm : Monotone g := by
    intro v w hvw
    induction w using Fin.induction with
    | zero => rw [Fin.le_zero_iff.1 hvw]
    | succ w ih =>
      rcases eq_or_lt_of_le hvw with h | h
      · rw [h]
      · have := ih (Fin.le_castSucc_iff.2 h)
        exact this.trans (hmono w.val w.isLt)
  have hf12 : ∀ v, rootTyp G u (e v) < 12 := fun v => (typ_spec hG hdeg u (e v) (he v)).1
  have hg12 : ∀ v : Fin 10, g v < 12 := fun v => by
    have := hrow v.val v.isLt; simp only [g, tyP]; omega
  have hfg : (fun v => rootTyp G u (e v)) = g := by
    refine mono_eq _ _ hmon hgm fun s => ?_
    rcases lt_or_ge s 12 with hs | hs
    ·
      have h1 : (univ.filter fun w => rootTyp G u (e w) = s).card = profN G u s := by
        rw [profN, ← card_image_of_injective _ hinj]
        congr 1
        ext x
        simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact ⟨he v, hv⟩
        · rintro ⟨hx, hxs⟩; obtain ⟨v, rfl⟩ := hsurj x hx; exact ⟨v, hxs, rfl⟩
      have h2 : (univ.filter fun w => g w = s).card = cntP (pD key) (pH key) s := by
        have := sumN_fin (fun v => if tyP (pD key) (pH key) v = s then 1 else 0)
        rw [cntP, card_filter]
        have h3 : ((∑ i : Fin 10, if g i = s then 1 else 0 : ℕ) : ℤ) =
            (sumN (fun v => if tyP (pD key) (pH key) v = s then 1 else 0) 10 : ℤ) := by
          rw [this]; push_cast; rfl
        exact_mod_cast h3
      rw [h1, h2, hcnt s hs, hkey, fldN_keyOf _ (profN_lt u hu) s hs]
    · have h1 : (univ.filter fun w => rootTyp G u (e w) = s) = ∅ :=
        filter_eq_empty_iff.2 fun v _ => by have := hf12 v; omega
      have h2 : (univ.filter fun w => g w = s) = ∅ :=
        filter_eq_empty_iff.2 fun v _ => by have := hg12 v; omega
      rw [h1, h2]
  have hty : ∀ v, rootTyp G u (e v) = g v := fun v => congrFun hfg v
  have hdh : ∀ v : Fin 10, (fldN (pD key) v : ℤ) = degR G (e v) ∧ (fldN (pH key) v : ℤ) = hS G u (e v) := by
    intro v
    obtain ⟨-, hd, hh⟩ := typ_spec hG hdeg u (e v) (he v)
    have hr := hrow v.val v.isLt
    rw [hty v] at hd hh
    simp only [g, tyP, dT, hT] at hd hh
    refine ⟨?_, ?_⟩
    · rw [← hd]; congr 1; omega
    · rw [← hh]; congr 1; omega
  refine ⟨e, hinj, he, hsurj, fun v => (hdh v).1, fun v => (hdh v).2, fun v => ?_, fun v => ?_⟩
  · have hr := hrow v.val v.isLt
    rw [← (hdh v).1, ← (hdh v).2]
    have : fldN (pC key) v + 1 + fldN (pH key) v = fldN (pD key) v := by omega
    omega
  · have hr := hrow v.val v.isLt; exact ⟨by omega, by omega⟩

structure HData (dP hP cP : ℕ) where
  D : ℕ
  hD : D ≤ 10
  F : List ℕ
  Lp : List ℕ
  s0 : ℕ
  htop : genRows (frontOk F) dP hP cP D 0 0 hP s0 % 2 = 1
  hchunk : ∀ k ∈ F, ∃ s, genRows (fun A _ => memN A Lp) dP hP cP (10 - D) D (k / 2 ^ 40) (k % 2 ^ 40) s % 2 = 1

def CensusExcl (dP hP A : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj], Valid G → (∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) →
    ∀ u, IsExtremalRoot G u → ∀ e : Fin 10 → Fin 22, Function.Injective e → (∀ v, G.Adj u (e v)) →
      (∀ w, G.Adj u w → ∃ v, e v = w) →
      (∀ v : Fin 10, (fldN dP v : ℤ) = degR G (e v)) → (∀ v : Fin 10, (fldN hP v : ℤ) = hS G u (e v)) →
      Encodes (fun a b => G.Adj (e a) (e b)) 10 A → False

end LeapsInBounds.Proofs.BookRamsey4722.TGlue
