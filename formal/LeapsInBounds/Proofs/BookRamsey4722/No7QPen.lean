module

public import LeapsInBounds.Proofs.BookRamsey4722.No7Ind
public import LeapsInBounds.Proofs.BookRamsey4722.No7QGen
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No7

open Finset

theorem sum_ind {n : ℕ} (s : Finset (Fin n)) : ∑ x : Fin n, (if x ∈ s then (1 : ℤ) else 0) = (s.card : ℤ) := by
  calc ∑ x : Fin n, (if x ∈ s then (1 : ℤ) else 0)
      = ∑ x : Fin n, (if x ∈ s then (1 : ℤ) else 0) * (if x ∈ s then 1 else 0) :=
        sum_congr rfl fun x _ => by split_ifs <;> simp
    _ = ((s ∩ s).card : ℤ) := ind_mul s s
    _ = (s.card : ℤ) := by rw [inter_self]

theorem pt3 (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] :
    ((if a then (1 : ℤ) else 0) + (if b then 1 else 0) + (if c then 1 else 0) - 1) *
      ((if a then (1 : ℤ) else 0) + (if b then 1 else 0) + (if c then 1 else 0) - 2) =
    2 * ((if a then (1 : ℤ) else 0) * (if b then 1 else 0) + (if a then (1 : ℤ) else 0) * (if c then 1 else 0) +
      (if b then (1 : ℤ) else 0) * (if c then 1 else 0)) -
    2 * ((if a then (1 : ℤ) else 0) + (if b then 1 else 0) + (if c then 1 else 0)) + 2 := by
  split_ifs <;> norm_num

namespace Wit

variable (W : Wit)

def cS (x y z : Fin 14) (i : Fin 7) : ℤ :=
  (if x ∈ W.X i then 1 else 0) + (if y ∈ W.X i then 1 else 0) + (if z ∈ W.X i then 1 else 0)

def cT (x y z v : Fin 14) : ℤ :=
  (if v ∈ W.B x then 1 else 0) + (if v ∈ W.B y then 1 else 0) + (if v ∈ W.B z then 1 else 0)

theorem sumX (t : Fin 14) : ∑ i : Fin 7, (if t ∈ W.X i then (1 : ℤ) else 0) = 3 := by
  have e : (fun i : Fin 7 => if t ∈ W.X i then (1 : ℤ) else 0) = fun i => if i ∈ W.col t then 1 else 0 :=
    funext fun i => by simp only [W.mem_col]
  rw [e, sum_ind]
  exact_mod_cast W.hcol t

theorem sumXX (s t : Fin 14) :
    ∑ i : Fin 7, (if s ∈ W.X i then (1 : ℤ) else 0) * (if t ∈ W.X i then 1 else 0) = ((W.col s ∩ W.col t).card : ℤ) := by
  rw [← ind_mul]
  exact sum_congr rfl fun i _ => by simp only [W.mem_col]

theorem sumB (t : Fin 14) : ∑ v : Fin 14, (if v ∈ W.B t then (1 : ℤ) else 0) = 7 := by
  rw [sum_ind]
  exact_mod_cast W.hBcard t

theorem sumS (x y z : Fin 14) :
    ∑ i, (W.cS x y z i - 1) * (W.cS x y z i - 2) =
      2 * (((W.col x ∩ W.col y).card : ℤ) + (W.col x ∩ W.col z).card + (W.col y ∩ W.col z).card) - 4 := by
  simp only [cS, pt3, sum_add_distrib, sum_sub_distrib, ← mul_sum, W.sumX, W.sumXX, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem sumT (x y z : Fin 14) :
    ∑ v, (W.cT x y z v - 1) * (W.cT x y z v - 2) =
      2 * (((W.B x ∩ W.B y).card : ℤ) + (W.B x ∩ W.B z).card + (W.B y ∩ W.B z).card) - 14 := by
  simp only [cT, pt3, sum_add_distrib, sum_sub_distrib, ← mul_sum, W.sumB, ind_mul, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem consec_nonneg (c : ℤ) : 0 ≤ (c - 1) * (c - 2) := by
  rcases le_or_gt c 1 with h | h
  · nlinarith
  · have : 2 ≤ c := by omega
    nlinarith

theorem consec_zero {c : ℤ} (h : (c - 1) * (c - 2) = 0) : 1 ≤ c ∧ c ≤ 2 := by
  rcases mul_eq_zero.1 h with h | h <;> omega

theorem tri_dom {x y z : Fin 14} (hxy : y ∈ W.B x) (hxz : z ∈ W.B x) (hyz : z ∈ W.B y) :
    (∀ i, 1 ≤ W.cS x y z i ∧ W.cS x y z i ≤ 2) ∧ (∀ v, 1 ≤ W.cT x y z v ∧ W.cT x y z v ≤ 2) := by
  have nxy : x ≠ y := fun h => by subst h; exact W.hBirr _ hxy
  have nxz : x ≠ z := fun h => by subst h; exact W.hBirr _ hxz
  have nyz : y ≠ z := fun h => by subst h; exact W.hBirr _ hyz
  have t1 : (W.col x ∩ W.col y).card + (W.B x ∩ W.B y).card = 3 := by
    have h := W.hTT x y nxy; simp only [hxy, ↓reduceIte] at h; exact h
  have t2 : (W.col x ∩ W.col z).card + (W.B x ∩ W.B z).card = 3 := by
    have h := W.hTT x z nxz; simp only [hxz, ↓reduceIte] at h; exact h
  have t3 : (W.col y ∩ W.col z).card + (W.B y ∩ W.B z).card = 3 := by
    have h := W.hTT y z nyz; simp only [hyz, ↓reduceIte] at h; exact h
  have hS := W.sumS x y z
  have hT := W.sumT x y z
  have n1 : 0 ≤ ∑ i, (W.cS x y z i - 1) * (W.cS x y z i - 2) := sum_nonneg fun i _ => consec_nonneg _
  have n2 : 0 ≤ ∑ v, (W.cT x y z v - 1) * (W.cT x y z v - 2) := sum_nonneg fun v _ => consec_nonneg _
  have z1 : ∑ i, (W.cS x y z i - 1) * (W.cS x y z i - 2) = 0 := by omega
  have z2 : ∑ v, (W.cT x y z v - 1) * (W.cT x y z v - 2) = 0 := by omega
  rw [sum_eq_zero_iff_of_nonneg fun i _ => consec_nonneg _] at z1
  rw [sum_eq_zero_iff_of_nonneg fun v _ => consec_nonneg _] at z2
  exact ⟨fun i => consec_zero (z1 i (mem_univ i)), fun v => consec_zero (z2 v (mem_univ v))⟩

theorem cross_le (w : Fin 14) : ∑ v ∈ W.B w, (W.col w ∩ W.col v).card ≤ 9 := by
  have e1 : ∀ v, (W.col w ∩ W.col v).card = ∑ i ∈ W.col w, if v ∈ W.X i then 1 else 0 := by
    intro v
    rw [← filter_mem_eq_inter, card_filter]
    exact sum_congr rfl fun i _ => by simp only [W.mem_col]
  have e2 : ∀ i ∈ W.col w, ∑ v ∈ W.B w, (if v ∈ W.X i then 1 else 0) ≤ 3 := by
    intro i hi
    rw [← card_filter]
    have h := W.hST i w
    rw [ite_eq_left ((W.mem_col w i).1 hi)] at h
    have e : (W.B w).filter (fun v => v ∈ W.X i) = W.X i ∩ W.B w := by
      ext v; simp only [mem_filter, mem_inter]; exact and_comm
    rw [e]; omega
  have hc : (W.col w).card = 3 := W.hcol w
  calc ∑ v ∈ W.B w, (W.col w ∩ W.col v).card
      = ∑ v ∈ W.B w, ∑ i ∈ W.col w, (if v ∈ W.X i then 1 else 0) := sum_congr rfl fun v _ => e1 v
    _ = ∑ i ∈ W.col w, ∑ v ∈ W.B w, (if v ∈ W.X i then 1 else 0) := sum_comm
    _ ≤ ∑ i ∈ W.col w, 3 := sum_le_sum e2
    _ = 9 := by rw [sum_const, hc]; rfl

theorem exists_tri : ∃ x y z : Fin 14, y ∈ W.B x ∧ z ∈ W.B x ∧ z ∈ W.B y := by
  by_contra hno
  push Not at hno
  have key : ∀ v ∈ W.B 0, (W.col 0 ∩ W.col v).card = 3 := by
    intro v hv
    have hne : (0 : Fin 14) ≠ v := fun h => by subst h; exact W.hBirr _ hv
    have h := W.hTT 0 v hne
    simp only [hv, ↓reduceIte] at h
    have e : W.B 0 ∩ W.B v = ∅ := by
      ext t
      simp only [mem_inter, Finset.notMem_empty, iff_false, not_and]
      exact fun h1 h2 => hno 0 v t hv h1 h2
    have h' : (W.col 0 ∩ W.col v).card + (W.B 0 ∩ W.B v).card = 3 := h
    rw [e, card_empty, add_zero] at h'
    exact h'
  have hsum : ∑ v ∈ W.B 0, (W.col 0 ∩ W.col v).card = 21 := by
    rw [sum_congr rfl key, sum_const, W.hBcard 0]; rfl
  have hle := W.cross_le 0
  omega

theorem tri_K {x y z : Fin 14} (hxy : y ∈ W.B x) (hxz : z ∈ W.B x) (hyz : z ∈ W.B y) :
    (W.col x ∩ W.col y).card + (W.col x ∩ W.col z).card + (W.col y ∩ W.col z).card = 2 := by
  have h1 := (W.tri_dom hxy hxz hyz).1
  have hS := W.sumS x y z
  have h0 : ∑ i, (W.cS x y z i - 1) * (W.cS x y z i - 2) = 0 := sum_eq_zero fun i _ => by
    have h2 := h1 i
    have h3 : W.cS x y z i = 1 ∨ W.cS x y z i = 2 := by omega
    rcases h3 with h | h <;> rw [h] <;> norm_num
  omega

theorem exists_disjoint_edge : ∃ x y : Fin 14, y ∈ W.B x ∧ W.col x ∩ W.col y = ∅ := by
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := W.exists_tri
  have h := W.tri_K hxy hxz hyz
  by_cases a : (W.col x ∩ W.col y).card = 0
  · exact ⟨x, y, hxy, card_eq_zero.1 a⟩
  by_cases b : (W.col x ∩ W.col z).card = 0
  · exact ⟨x, z, hxz, card_eq_zero.1 b⟩
  · exact ⟨y, z, hyz, card_eq_zero.1 (by omega)⟩

def pagesOf (x y : Fin 14) : Finset (Fin 14) := W.B x ∩ W.B y

def cOf (x y : Fin 14) : Finset (Fin 14) := univ.filter fun v => v = x ∨ v = y ∨ (v ∉ W.B x ∧ v ∉ W.B y)

def lOf (x y : Fin 14) : Finset (Fin 14) := univ.filter fun v => v ∉ W.pagesOf x y ∧ v ∉ W.cOf x y

theorem tt (w v : Fin 14) (h : w ≠ v) :
    (W.col w ∩ W.col v).card + (W.B w ∩ W.B v).card = if v ∈ W.B w then 3 else 6 := W.hTT w v h

theorem bs {w v : Fin 14} (h : v ∈ W.B w) : w ∈ W.B v := (W.hBsymm w v).1 h

theorem ne_of_adj {w v : Fin 14} (h : v ∈ W.B w) : w ≠ v := fun e => by subst e; exact W.hBirr _ h

theorem mem_pages {x y p : Fin 14} : p ∈ W.pagesOf x y ↔ p ∈ W.B x ∧ p ∈ W.B y := mem_inter

theorem mem_cOf {x y v : Fin 14} : v ∈ W.cOf x y ↔ v = x ∨ v = y ∨ (v ∉ W.B x ∧ v ∉ W.B y) := by
  simp [cOf]

theorem mem_lOf {x y v : Fin 14} : v ∈ W.lOf x y ↔ v ∉ W.pagesOf x y ∧ v ∉ W.cOf x y := by
  simp [lOf]

theorem pages_card {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) : (W.pagesOf x y).card = 3 := by
  have h := W.tt x y (W.ne_of_adj hxy)
  rw [ite_eq_left hxy, hd, card_empty, zero_add] at h
  exact h

theorem pages_indep {x y : Fin 14} (hxy : y ∈ W.B x) {p q : Fin 14} (hp : p ∈ W.pagesOf x y)
    (hq : q ∈ W.pagesOf x y) : q ∉ W.B p := by
  intro hpq
  rw [mem_pages] at hp hq
  have h := ((W.tri_dom hp.1 hq.1 hpq).2 y).2
  have h1 : y ∈ W.B x := hxy
  have h2 : y ∈ W.B p := W.bs hp.2
  have h3 : y ∈ W.B q := W.bs hq.2
  simp [cT, h1, h2, h3] at h

theorem exists_omit {x y : Fin 14} (hd : W.col x ∩ W.col y = ∅) : ∃ i, i ∉ W.col x ∧ i ∉ W.col y := by
  by_contra h
  push Not at h
  have hsub : (univ : Finset (Fin 7)) ⊆ W.col x ∪ W.col y := fun i _ => by
    by_cases hx : i ∈ W.col x
    · exact mem_union_left _ hx
    · exact mem_union_right _ (h i hx)
  have h1 := card_le_card hsub
  have h2 := card_union_add_card_inter (W.col x) (W.col y)
  rw [hd, card_empty, add_zero] at h2
  have hx : (W.col x).card = 3 := W.hcol x
  have hy : (W.col y).card = 3 := W.hcol y
  have h7 : (univ : Finset (Fin 7)).card = 7 := by simp
  omega

theorem pages_i {x y : Fin 14} (hxy : y ∈ W.B x) {i : Fin 7} (hi : i ∉ W.col x ∧ i ∉ W.col y) {p : Fin 14}
    (hp : p ∈ W.pagesOf x y) : i ∈ W.col p := by
  rw [mem_pages] at hp
  have h := ((W.tri_dom hxy hp.1 hp.2).1 i).1
  have hx : x ∉ W.X i := fun h' => hi.1 ((W.mem_col x i).2 h')
  have hy : y ∉ W.X i := fun h' => hi.2 ((W.mem_col y i).2 h')
  by_contra hpi
  have hp' : p ∉ W.X i := fun h' => hpi ((W.mem_col p i).2 h')
  simp [cS, hx, hy, hp'] at h

theorem c_sees_pages {x y : Fin 14} (hxy : y ∈ W.B x) {p c : Fin 14} (hp : p ∈ W.pagesOf x y)
    (hc : c ∈ W.cOf x y) : c ∈ W.B p := by
  rw [mem_pages] at hp
  rw [mem_cOf] at hc
  rcases hc with rfl | rfl | ⟨h1, h2⟩
  · exact W.bs hp.1
  · exact W.bs hp.2
  · have h := ((W.tri_dom hxy hp.1 hp.2).2 c).1
    by_contra h3
    simp [cT, h1, h2, h3] at h

theorem cOf_eq {x y : Fin 14} : W.cOf x y = (univ \ (W.B x ∪ W.B y)) ∪ {x, y} := by
  ext v
  simp only [mem_cOf, mem_union, mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
  tauto

theorem cOf_card {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) : (W.cOf x y).card = 5 := by
  have hne := W.ne_of_adj hxy
  have hun := card_union_add_card_inter (W.B x) (W.B y)
  have hbx : (W.B x).card = 7 := W.hBcard x
  have hby : (W.B y).card = 7 := W.hBcard y
  have hp : (W.B x ∩ W.B y).card = 3 := by
    have h := W.tt x y hne
    rw [ite_eq_left hxy] at h
    have hk : (W.col x ∩ W.col y).card ≤ 3 := by omega
    rw [hd, card_empty] at h
    omega
  rw [W.cOf_eq]
  have hU : (W.B x ∪ W.B y).card = 11 := by omega
  have hc : (univ \ (W.B x ∪ W.B y)).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), hU]; simp
  have hint : (univ \ (W.B x ∪ W.B y)) ∩ {x, y} = ∅ := by
    ext v
    simp only [mem_inter, mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    intro hv h
    rcases h with h | h
    · rw [h] at hv; exact hv (Or.inr (W.bs hxy))
    · rw [h] at hv; exact hv (Or.inl hxy)
  have h2 := card_union_add_card_inter (univ \ (W.B x ∪ W.B y)) {x, y}
  rw [hint, card_empty, add_zero, hc, card_pair hne] at h2
  exact h2

theorem lOf_card {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) : (W.lOf x y).card = 6 := by
  have e : W.lOf x y = univ \ (W.pagesOf x y ∪ W.cOf x y) := by
    ext v; simp only [mem_lOf, mem_sdiff, mem_univ, true_and, mem_union, not_or]
  have hint : W.pagesOf x y ∩ W.cOf x y = ∅ := by
    ext v
    simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, mem_pages, mem_cOf]
    rintro ⟨h1, h2⟩ (h | h | ⟨h3, _⟩)
    · rw [h] at h1; exact W.hBirr x h1
    · rw [h] at h2; exact W.hBirr y h2
    · exact h3 h1
  have h2 := card_union_add_card_inter (W.pagesOf x y) (W.cOf x y)
  rw [hint, card_empty, add_zero, W.pages_card hxy hd, W.cOf_card hxy hd] at h2
  rw [e, card_sdiff_of_subset (subset_univ _), h2]; simp

theorem pages_meet {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
    (hi : i ∉ W.col x ∧ i ∉ W.col y) {p q : Fin 14} (hp : p ∈ W.pagesOf x y) (hq : q ∈ W.pagesOf x y)
    (hpq : p ≠ q) : W.col p ∩ W.col q = {i} ∧ W.B p ∩ W.B q = W.cOf x y := by
  have h := W.tt p q hpq
  rw [ite_eq_right (W.pages_indep hxy hp hq)] at h
  have hsub : W.cOf x y ⊆ W.B p ∩ W.B q := fun c hc =>
    mem_inter.2 ⟨W.c_sees_pages hxy hp hc, W.c_sees_pages hxy hq hc⟩
  have hi2 : i ∈ W.col p ∩ W.col q := mem_inter.2 ⟨W.pages_i hxy hi hp, W.pages_i hxy hi hq⟩
  have h5 := card_le_card hsub
  rw [W.cOf_card hxy hd] at h5
  have h1 : 1 ≤ (W.col p ∩ W.col q).card := card_pos.2 ⟨i, hi2⟩
  have e1 : (W.col p ∩ W.col q).card = 1 := by omega
  have e5 : (W.B p ∩ W.B q).card = 5 := by omega
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := card_eq_one.1 e1
    rw [ha] at hi2 ⊢
    rw [mem_singleton.1 hi2]
  · exact (eq_of_subset_of_card_le hsub (by rw [e5, W.cOf_card hxy hd])).symm

theorem pages_L {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {p : Fin 14}
    (hp : p ∈ W.pagesOf x y) : ((W.lOf x y).filter fun l => l ∈ W.B p).card = 2 := by
  have e : (W.lOf x y).filter (fun l => l ∈ W.B p) = W.B p \ W.cOf x y := by
    ext l
    simp only [mem_filter, mem_lOf, mem_sdiff]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩
      exact ⟨⟨fun hl => W.pages_indep hxy hp hl h3, h2⟩, h3⟩
  have hsub : W.cOf x y ⊆ W.B p := fun c hc => W.c_sees_pages hxy hp hc
  rw [e, card_sdiff_of_subset hsub, W.hBcard p, W.cOf_card hxy hd]

theorem l_one_page {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
    (hi : i ∉ W.col x ∧ i ∉ W.col y) {l : Fin 14} (hl : l ∈ W.lOf x y) :
    ((W.pagesOf x y).filter fun p => l ∈ W.B p).card = 1 := by
  have hle : ∀ l ∈ W.lOf x y, ((W.pagesOf x y).filter fun p => l ∈ W.B p).card ≤ 1 := by
    intro l hl
    refine card_le_one.2 fun p hp q hq => ?_
    rw [mem_filter] at hp hq
    by_contra hpq
    have e := (W.pages_meet hxy hd hi hp.1 hq.1 hpq).2
    have hlC : l ∈ W.cOf x y := e ▸ mem_inter.2 ⟨hp.2, hq.2⟩
    exact (W.mem_lOf.1 hl).2 hlC
  have hsum : ∑ l ∈ W.lOf x y, ((W.pagesOf x y).filter fun p => l ∈ W.B p).card = ∑ l ∈ W.lOf x y, 1 := by
    have e1 : ∑ l ∈ W.lOf x y, ((W.pagesOf x y).filter fun p => l ∈ W.B p).card =
        ∑ p ∈ W.pagesOf x y, ((W.lOf x y).filter fun l => l ∈ W.B p).card := by
      simp only [card_filter]; exact sum_comm
    rw [e1, sum_congr rfl fun p hp => W.pages_L hxy hd hp]
    simp [W.pages_card hxy hd, W.lOf_card hxy hd]
  exact (sum_eq_sum_iff_of_le hle).1 hsum l hl

theorem frame {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) :
    (W.pagesOf x y).card = 3 ∧ (W.cOf x y).card = 5 ∧ (W.lOf x y).card = 6 ∧
    (∀ p ∈ W.pagesOf x y, ∀ q ∈ W.pagesOf x y, q ∉ W.B p) ∧
    (∀ p ∈ W.pagesOf x y, ∀ c ∈ W.cOf x y, c ∈ W.B p) ∧
    (∀ p ∈ W.pagesOf x y, ((W.lOf x y).filter fun l => l ∈ W.B p).card = 2) ∧
    (∀ l ∈ W.lOf x y, ((W.pagesOf x y).filter fun p => l ∈ W.B p).card = 1) ∧
    ∃ i : Fin 7, i ∉ W.col x ∧ i ∉ W.col y ∧ (∀ p ∈ W.pagesOf x y, i ∈ W.col p) ∧
      ∀ p ∈ W.pagesOf x y, ∀ q ∈ W.pagesOf x y, p ≠ q → W.col p ∩ W.col q = {i} := by
  obtain ⟨i, hi1, hi2⟩ := W.exists_omit hd
  exact ⟨W.pages_card hxy hd, W.cOf_card hxy hd, W.lOf_card hxy hd, fun p hp q hq => W.pages_indep hxy hp hq,
    fun p hp c hc => W.c_sees_pages hxy hp hc, fun p hp => W.pages_L hxy hd hp,
    fun l hl => W.l_one_page hxy hd ⟨hi1, hi2⟩ hl, i, hi1, hi2, fun p hp => W.pages_i hxy ⟨hi1, hi2⟩ hp,
    fun p hp q hq hpq => (W.pages_meet hxy hd ⟨hi1, hi2⟩ hp hq hpq).1⟩

theorem pc_disj {x y : Fin 14} : W.pagesOf x y ∩ W.cOf x y = ∅ := by
  ext v
  simp only [mem_inter, Finset.notMem_empty, iff_false, not_and, mem_pages, mem_cOf]
  rintro ⟨h1, h2⟩ (h | h | ⟨h3, _⟩)
  · rw [h] at h1; exact W.hBirr x h1
  · rw [h] at h2; exact W.hBirr y h2
  · exact h3 h1

theorem part {x y : Fin 14} (v : Fin 14) : v ∈ W.pagesOf x y ∨ v ∈ W.cOf x y ∨ v ∈ W.lOf x y := by
  by_cases h1 : v ∈ W.pagesOf x y
  · exact Or.inl h1
  by_cases h2 : v ∈ W.cOf x y
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (W.mem_lOf.2 ⟨h1, h2⟩))

theorem cnt3 {x y : Fin 14} (w : Fin 14) :
    (W.pagesOf x y ∩ W.B w).card + (W.cOf x y ∩ W.B w).card + (W.lOf x y ∩ W.B w).card = 7 := by
  have e : ∀ v, (if v ∈ W.B w then (1 : ℤ) else 0) =
      (if v ∈ W.pagesOf x y then 1 else 0) * (if v ∈ W.B w then 1 else 0) +
      (if v ∈ W.cOf x y then 1 else 0) * (if v ∈ W.B w then 1 else 0) +
      (if v ∈ W.lOf x y then 1 else 0) * (if v ∈ W.B w then 1 else 0) := by
    intro v
    have hpc : ¬ (v ∈ W.pagesOf x y ∧ v ∈ W.cOf x y) := fun h => by
      have := W.pc_disj (x := x) (y := y); rw [eq_empty_iff_forall_notMem] at this
      exact this v (mem_inter.2 h)
    have hl : v ∈ W.lOf x y ↔ v ∉ W.pagesOf x y ∧ v ∉ W.cOf x y := W.mem_lOf
    by_cases h1 : v ∈ W.pagesOf x y <;> by_cases h2 : v ∈ W.cOf x y <;> by_cases h3 : v ∈ W.B w <;>
      simp_all
  have h := W.sumB w
  rw [sum_congr rfl fun v _ => e v, sum_add_distrib, sum_add_distrib, ind_mul, ind_mul, ind_mul] at h
  omega

theorem cnt_c {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {c : Fin 14} (hc : c ∈ W.cOf x y) :
    (W.cOf x y ∩ W.B c).card + (W.lOf x y ∩ W.B c).card = 4 := by
  have h := W.cnt3 (x := x) (y := y) c
  have e : W.pagesOf x y ∩ W.B c = W.pagesOf x y := inter_eq_left.2 fun p hp => W.bs (W.c_sees_pages hxy hp hc)
  rw [e, W.pages_card hxy hd] at h
  omega

theorem c_edge {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {c d : Fin 14} (hc : c ∈ W.cOf x y)
    (hdC : d ∈ W.cOf x y) (hcd : d ∈ W.B c) : W.col c ∩ W.col d = ∅ ∧ W.B c ∩ W.B d = W.pagesOf x y := by
  have h := W.tt c d (W.ne_of_adj hcd)
  rw [ite_eq_left hcd] at h
  have hsub : W.pagesOf x y ⊆ W.B c ∩ W.B d := fun p hp =>
    mem_inter.2 ⟨W.bs (W.c_sees_pages hxy hp hc), W.bs (W.c_sees_pages hxy hp hdC)⟩
  have h3 := card_le_card hsub
  rw [W.pages_card hxy hd] at h3
  have e0 : (W.col c ∩ W.col d).card = 0 := by omega
  exact ⟨card_eq_zero.1 e0, (eq_of_subset_of_card_le hsub (by rw [W.pages_card hxy hd]; omega)).symm⟩

theorem c_edge_i {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
    (hi : i ∉ W.col x ∧ i ∉ W.col y) {c d : Fin 14} (hc : c ∈ W.cOf x y) (hdC : d ∈ W.cOf x y)
    (hcd : d ∈ W.B c) : i ∉ W.col c ∧ i ∉ W.col d := by
  obtain ⟨hcd0, hP⟩ := W.c_edge hxy hd hc hdC hcd
  obtain ⟨j, hj1, hj2⟩ := W.exists_omit hcd0
  have hpj : ∀ p ∈ W.pagesOf x y, j ∈ W.col p := fun p hp =>
    W.pages_i hcd ⟨hj1, hj2⟩ (by rw [pagesOf, hP]; exact hp)
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 (by rw [W.pages_card hxy hd]; norm_num : 1 < (W.pagesOf x y).card)
  have hm := (W.pages_meet hxy hd hi hp hq hpq).1
  have hj : j ∈ W.col p ∩ W.col q := mem_inter.2 ⟨hpj p hp, hpj q hq⟩
  rw [hm, mem_singleton] at hj
  subst hj
  exact ⟨hj1, hj2⟩

theorem pl_disj {x y : Fin 14} {v : Fin 14} (hp : v ∈ W.pagesOf x y) (hl : v ∈ W.lOf x y) : False :=
  (W.mem_lOf.1 hl).1 hp

theorem cl_disj {x y : Fin 14} {v : Fin 14} (hc : v ∈ W.cOf x y) (hl : v ∈ W.lOf x y) : False :=
  (W.mem_lOf.1 hl).2 hc

theorem c_deg_le {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
    (hi : i ∉ W.col x ∧ i ∉ W.col y) {c : Fin 14} (hc : c ∈ W.cOf x y) : (W.cOf x y ∩ W.B c).card ≤ 1 := by
  refine card_le_one.2 fun d hdm e hem => ?_
  rw [mem_inter] at hdm hem
  by_contra hde
  obtain ⟨hcd, -⟩ := W.c_edge hxy hd hc hdm.1 hdm.2
  obtain ⟨hce, -⟩ := W.c_edge hxy hd hc hem.1 hem.2
  obtain ⟨hic, hid⟩ := W.c_edge_i hxy hd hi hc hdm.1 hdm.2
  obtain ⟨-, hie⟩ := W.c_edge_i hxy hd hi hc hem.1 hem.2
  have hc3 : (W.col c).card = 3 := W.hcol c
  have hRc : (univ \ insert i (W.col c)).card = 3 := by
    rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem hic, hc3]; simp
  have hsubR : ∀ t, W.col c ∩ W.col t = ∅ → i ∉ W.col t → W.col t ⊆ univ \ insert i (W.col c) := by
    intro t ht hit j hj
    rw [mem_sdiff, mem_insert]
    refine ⟨mem_univ _, ?_⟩
    rintro (h | h)
    · rw [h] at hj; exact hit hj
    · exact (eq_empty_iff_forall_notMem.1 ht j) (mem_inter.2 ⟨h, hj⟩)
  have e1 : W.col d = univ \ insert i (W.col c) :=
    eq_of_subset_of_card_le (hsubR d hcd hid) (by rw [hRc]; exact (W.hcol d).ge)
  have e2 : W.col e = univ \ insert i (W.col c) :=
    eq_of_subset_of_card_le (hsubR e hce hie) (by rw [hRc]; exact (W.hcol e).ge)
  have h := W.tt d e hde
  have hsub : insert c (W.pagesOf x y) ⊆ W.B d ∩ W.B e := by
    intro v hv
    rw [mem_insert] at hv
    rcases hv with rfl | hv
    · exact mem_inter.2 ⟨W.bs hdm.2, W.bs hem.2⟩
    · exact mem_inter.2 ⟨W.bs (W.c_sees_pages hxy hv hdm.1), W.bs (W.c_sees_pages hxy hv hem.1)⟩
  have hcP : c ∉ W.pagesOf x y := fun h => (eq_empty_iff_forall_notMem.1 W.pc_disj c) (mem_inter.2 ⟨h, hc⟩)
  have h4 := card_le_card hsub
  rw [card_insert_of_notMem hcP, W.pages_card hxy hd] at h4
  rw [e1, e2, inter_self, hRc] at h
  split_ifs at h <;> omega

theorem iso_L {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {z : Fin 14} (hz : z ∈ W.cOf x y)
    (hiso : ∀ d ∈ W.cOf x y, d ∉ W.B z) : (W.lOf x y ∩ W.B z).card = 4 := by
  have h := W.cnt_c hxy hd hz
  have e : W.cOf x y ∩ W.B z = ∅ := by
    ext v; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and]; exact hiso v
  rw [e, card_empty, zero_add] at h
  exact h

theorem col_cover {x y : Fin 14} (hd : W.col x ∩ W.col y = ∅) {i : Fin 7} (hi : i ∉ W.col x ∧ i ∉ W.col y)
    {j : Fin 7} (hj : j ≠ i) : j ∈ W.col x ∨ j ∈ W.col y := by
  by_contra h
  push Not at h
  have hsub : W.col x ∪ W.col y ⊆ univ \ {i, j} := by
    intro k hk
    rw [mem_sdiff, mem_insert, mem_singleton]
    refine ⟨mem_univ _, ?_⟩
    rintro (rfl | rfl)
    · rcases mem_union.1 hk with h' | h'
      · exact hi.1 h'
      · exact hi.2 h'
    · rcases mem_union.1 hk with h' | h'
      · exact h.1 h'
      · exact h.2 h'
  have h1 := card_le_card hsub
  have h2 := card_union_add_card_inter (W.col x) (W.col y)
  rw [hd, card_empty, add_zero] at h2
  have hx : (W.col x).card = 3 := W.hcol x
  have hy : (W.col y).card = 3 := W.hcol y
  rw [card_sdiff_of_subset (subset_univ _), card_pair hj.symm] at h1
  simp at h1
  omega

theorem iso_i {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
    (hi : i ∉ W.col x ∧ i ∉ W.col y) {z : Fin 14} (hz : z ∈ W.cOf x y)
    (hiso : ∀ d ∈ W.cOf x y, d ∉ W.B z) : i ∈ W.col z := by
  have hxC : x ∈ W.cOf x y := W.mem_cOf.2 (Or.inl rfl)
  have hyC : y ∈ W.cOf x y := W.mem_cOf.2 (Or.inr (Or.inl rfl))
  have hzx : z ∉ W.B x := fun h => hiso x hxC (W.bs h)
  have hzy : z ∉ W.B y := fun h => hiso y hyC (W.bs h)
  have nzx : z ≠ x := fun h => by rw [h] at hiso; exact hiso y hyC hxy
  have nzy : z ≠ y := fun h => by rw [h] at hiso; exact hiso x hxC (W.bs hxy)
  have t1 := W.tt z x nzx
  have t2 := W.tt z y nzy
  rw [ite_eq_right fun h => hzx (W.bs h)] at t1
  rw [ite_eq_right fun h => hzy (W.bs h)] at t2

  have hT : ∀ v, (if v ∈ W.B z then (1 : ℤ) else 0) * (if v ∈ W.B x then 1 else 0) +
      (if v ∈ W.B z then (1 : ℤ) else 0) * (if v ∈ W.B y then 1 else 0) =
      2 * ((if v ∈ W.pagesOf x y then (1 : ℤ) else 0) * (if v ∈ W.B z then 1 else 0)) +
      (if v ∈ W.lOf x y then (1 : ℤ) else 0) * (if v ∈ W.B z then 1 else 0) := by
    intro v
    rcases W.part (x := x) (y := y) v with hv | hv | hv
    · have hl : v ∉ W.lOf x y := fun h => W.pl_disj hv h
      have hb := W.mem_pages.1 hv
      by_cases e : v ∈ W.B z <;> simp [hv, hl, hb.1, hb.2, e]
    · have hp : v ∉ W.pagesOf x y := fun h => (eq_empty_iff_forall_notMem.1 W.pc_disj v) (mem_inter.2 ⟨h, hv⟩)
      have hl : v ∉ W.lOf x y := fun h => W.cl_disj hv h
      have hvz : v ∉ W.B z := fun h => hiso v hv h
      simp [hp, hl, hvz]
    · have hp0 : v ∉ W.pagesOf x y := (W.mem_lOf.1 hv).1
      have hp : v ∉ W.pagesOf x y := hp0
      have hc : v ∉ W.cOf x y := (W.mem_lOf.1 hv).2
      rw [mem_pages] at hp
      rw [mem_cOf] at hc
      push Not at hc
      by_cases a : v ∈ W.B x <;> by_cases b : v ∈ W.B y <;> by_cases e : v ∈ W.B z <;> simp_all
  have sT := sum_congr rfl fun v (_ : v ∈ univ) => hT v
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ind_mul, ind_mul, ind_mul, ind_mul] at sT
  have hP : W.pagesOf x y ∩ W.B z = W.pagesOf x y := inter_eq_left.2 fun p hp => W.bs (W.c_sees_pages hxy hp hz)
  rw [hP, W.pages_card hxy hd, W.iso_L hxy hd hz hiso] at sT

  have hS : ∀ j, (if j ∈ W.col z then (1 : ℤ) else 0) * (if j ∈ W.col x then 1 else 0) +
      (if j ∈ W.col z then (1 : ℤ) else 0) * (if j ∈ W.col y then 1 else 0) =
      (if j ∈ W.col z then (1 : ℤ) else 0) - (if j ∈ W.col z then (1 : ℤ) else 0) * (if j ∈ ({i} : Finset (Fin 7)) then 1 else 0) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [hi.1, hi.2]
    · have hxy' : ¬ (j ∈ W.col x ∧ j ∈ W.col y) := fun h => (eq_empty_iff_forall_notMem.1 hd j) (mem_inter.2 h)
      rcases W.col_cover hd hi hj with h | h <;> by_cases hz' : j ∈ W.col z <;> simp_all
  have sS := sum_congr rfl fun j (_ : j ∈ univ) => hS j
  rw [sum_add_distrib, ind_mul, ind_mul, sum_sub_distrib, sum_ind, ind_mul] at sS
  have hz3 : (W.col z).card = 3 := W.hcol z
  by_contra hiz
  have e0 : W.col z ∩ {i} = ∅ := by
    ext j; simp only [mem_inter, mem_singleton, Finset.notMem_empty, iff_false, not_and]; rintro hj rfl; exact hiz hj
  rw [e0, card_empty, hz3] at sS
  have ezx : W.col z ∩ W.col x = W.col z ∩ W.col x := rfl
  have e1 : (W.col z ∩ W.col x).card + (W.B z ∩ W.B x).card = 6 := t1
  have e2 : (W.col z ∩ W.col y).card + (W.B z ∩ W.B y).card = 6 := t2
  omega

theorem iso_pair {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
    (hi : i ∉ W.col x ∧ i ∉ W.col y) {z z' : Fin 14} (hz : z ∈ W.cOf x y) (hz' : z' ∈ W.cOf x y) (hne : z ≠ z')
    (hiso : ∀ d ∈ W.cOf x y, d ∉ W.B z) (hiso' : ∀ d ∈ W.cOf x y, d ∉ W.B z') :
    (W.lOf x y ∩ W.B z ∩ W.B z').card = 2 := by
  have h := W.tt z z' hne
  rw [ite_eq_right (hiso z' hz')] at h
  have hi2 : i ∈ W.col z ∩ W.col z' := mem_inter.2 ⟨W.iso_i hxy hd hi hz hiso, W.iso_i hxy hd hi hz' hiso'⟩
  have h1 : 1 ≤ (W.col z ∩ W.col z').card := card_pos.2 ⟨i, hi2⟩
  have hsub : W.pagesOf x y ∪ (W.lOf x y ∩ W.B z ∩ W.B z') ⊆ W.B z ∩ W.B z' := by
    intro v hv
    rcases mem_union.1 hv with hv | hv
    · exact mem_inter.2 ⟨W.bs (W.c_sees_pages hxy hv hz), W.bs (W.c_sees_pages hxy hv hz')⟩
    · rw [mem_inter, mem_inter] at hv; exact mem_inter.2 ⟨hv.1.2, hv.2⟩
  have hdis : W.pagesOf x y ∩ (W.lOf x y ∩ W.B z ∩ W.B z') = ∅ := by
    ext v; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hp hl _; exact W.pl_disj hp hl.1
  have hu := card_union_add_card_inter (W.pagesOf x y) (W.lOf x y ∩ W.B z ∩ W.B z')
  rw [hdis, card_empty, add_zero, W.pages_card hxy hd] at hu
  have hle := card_le_card hsub
  have hu2 := card_union_add_card_inter (W.lOf x y ∩ W.B z) (W.lOf x y ∩ W.B z')
  have e : (W.lOf x y ∩ W.B z) ∩ (W.lOf x y ∩ W.B z') = W.lOf x y ∩ W.B z ∩ W.B z' := by
    ext v; simp only [mem_inter]; tauto
  rw [e, W.iso_L hxy hd hz hiso, W.iso_L hxy hd hz' hiso'] at hu2
  have hL : (W.lOf x y ∩ W.B z) ∪ (W.lOf x y ∩ W.B z') ⊆ W.lOf x y := union_subset inter_subset_left inter_subset_left
  have h6 := card_le_card hL
  rw [W.lOf_card hxy hd] at h6
  omega

theorem c_graph {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
    (hi : i ∉ W.col x ∧ i ∉ W.col y) :
    (∀ c ∈ W.cOf x y, ((W.cOf x y).filter fun d => d ∈ W.B c).card ≤ 1) ∧
    (∀ c ∈ W.cOf x y, ∀ d ∈ W.cOf x y, d ∈ W.B c →
      W.col c ∩ W.col d = ∅ ∧ i ∉ W.col c ∧ ((W.lOf x y).filter fun l => l ∈ W.B c).card = 3 ∧
      ((W.lOf x y).filter fun l => l ∈ W.B c ∧ l ∈ W.B d) = ∅) ∧
    (∀ z ∈ W.cOf x y, (∀ d ∈ W.cOf x y, d ∉ W.B z) →
      i ∈ W.col z ∧ ((W.lOf x y).filter fun l => l ∈ W.B z).card = 4) ∧
    (∀ z ∈ W.cOf x y, ∀ z' ∈ W.cOf x y, z ≠ z' → (∀ d ∈ W.cOf x y, d ∉ W.B z) →
      (∀ d ∈ W.cOf x y, d ∉ W.B z') → ((W.lOf x y).filter fun l => l ∈ W.B z ∧ l ∈ W.B z').card = 2) := by
  have fL : ∀ c, (W.lOf x y).filter (fun l => l ∈ W.B c) = W.lOf x y ∩ W.B c := fun c => filter_mem_eq_inter
  refine ⟨fun c hc => ?_, fun c hc d hdC hcd => ?_, fun z hz hiso => ?_, fun z hz z' hz' hne hiso hiso' => ?_⟩
  · rw [filter_mem_eq_inter]; exact W.c_deg_le hxy hd hi hc
  · obtain ⟨h0, hP⟩ := W.c_edge hxy hd hc hdC hcd
    refine ⟨h0, (W.c_edge_i hxy hd hi hc hdC hcd).1, ?_, ?_⟩
    · have h4 := W.cnt_c hxy hd hc
      have h1 := W.c_deg_le hxy hd hi hc
      have h1' : 1 ≤ (W.cOf x y ∩ W.B c).card := card_pos.2 ⟨d, mem_inter.2 ⟨hdC, hcd⟩⟩
      rw [fL]; omega
    · ext l
      simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hl h1 h2
      have : l ∈ W.pagesOf x y := hP ▸ mem_inter.2 ⟨h1, h2⟩
      exact W.pl_disj this hl
  · exact ⟨W.iso_i hxy hd hi hz hiso, by rw [fL]; exact W.iso_L hxy hd hz hiso⟩
  · have e : (W.lOf x y).filter (fun l => l ∈ W.B z ∧ l ∈ W.B z') = W.lOf x y ∩ W.B z ∩ W.B z' := by
      ext l; simp only [mem_filter, mem_inter, and_assoc]
    rw [e]; exact W.iso_pair hxy hd hi hz hz' hne hiso hiso'

theorem symm_filter (s : Finset (Fin 14)) (w : Fin 14) : s.filter (fun c => w ∈ W.B c) = s ∩ W.B w := by
  ext c; simp only [mem_filter, mem_inter]; exact ⟨fun h => ⟨h.1, W.bs h.2⟩, fun h => ⟨h.1, W.bs h.2⟩⟩

theorem cL {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
    (hi : i ∉ W.col x ∧ i ∉ W.col y) {c : Fin 14} (hc : c ∈ W.cOf x y) :
    (W.lOf x y ∩ W.B c).card = 3 + (if i ∈ W.col c then 1 else 0) := by
  by_cases h : ∃ d ∈ W.cOf x y, d ∈ W.B c
  · obtain ⟨d, hdC, hcd⟩ := h
    have hic := (W.c_edge_i hxy hd hi hc hdC hcd).1
    have h4 := W.cnt_c hxy hd hc
    have h1 := W.c_deg_le hxy hd hi hc
    have h1' : 1 ≤ (W.cOf x y ∩ W.B c).card := card_pos.2 ⟨d, mem_inter.2 ⟨hdC, hcd⟩⟩
    rw [ite_eq_right hic]; omega
  · push Not at h
    rw [ite_eq_left (W.iso_i hxy hd hi hc h), W.iso_L hxy hd hc h]

theorem l_page {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
    (hi : i ∉ W.col x ∧ i ∉ W.col y) {l : Fin 14} (hl : l ∈ W.lOf x y) : ∃ p ∈ W.pagesOf x y, l ∈ W.B p := by
  obtain ⟨p, hp⟩ := card_eq_one.1 (W.l_one_page hxy hd hi hl)
  have h : p ∈ (W.pagesOf x y).filter fun p => l ∈ W.B p := by rw [hp]; exact mem_singleton_self p
  rw [mem_filter] at h
  exact ⟨p, h.1, h.2⟩

theorem lb_le {x y : Fin 14} (hxy : y ∈ W.B x) {i : Fin 7} (hi : i ∉ W.col x ∧ i ∉ W.col y) {l p : Fin 14}
    (hl : l ∈ W.lOf x y) (hp : p ∈ W.pagesOf x y) (hlp : l ∈ W.B p) :
    (W.cOf x y ∩ W.B l).card + (if i ∈ W.col l then 1 else 0) + (W.lOf x y ∩ W.B l ∩ W.B p).card ≤ 3 := by
  have hne : l ≠ p := fun e => by subst e; exact W.pl_disj hp hl
  have h := W.tt l p hne
  rw [ite_eq_left (W.bs hlp)] at h
  have hsub : (W.cOf x y ∩ W.B l) ∪ (W.lOf x y ∩ W.B l ∩ W.B p) ⊆ W.B l ∩ W.B p := by
    intro v hv
    rcases mem_union.1 hv with hv | hv
    · rw [mem_inter] at hv; exact mem_inter.2 ⟨hv.2, W.c_sees_pages hxy hp hv.1⟩
    · rw [mem_inter, mem_inter] at hv; exact mem_inter.2 ⟨hv.1.2, hv.2⟩
  have hdis : (W.cOf x y ∩ W.B l) ∩ (W.lOf x y ∩ W.B l ∩ W.B p) = ∅ := by
    ext v; simp only [mem_inter, Finset.notMem_empty, iff_false]
    intro h'; exact W.cl_disj h'.1.1 h'.2.1.1
  have hu := card_union_add_card_inter (W.cOf x y ∩ W.B l) (W.lOf x y ∩ W.B l ∩ W.B p)
  rw [hdis, card_empty, add_zero] at hu
  have hle := card_le_card hsub
  have hi1 : (if i ∈ W.col l then 1 else 0) ≤ (W.col l ∩ W.col p).card := by
    split_ifs with hil
    · exact card_pos.2 ⟨i, mem_inter.2 ⟨hil, W.pages_i hxy hi hp⟩⟩
    · exact Nat.zero_le _
  omega

theorem dc (s t : Finset (Fin 14)) : ∑ l ∈ s, (t ∩ W.B l).card = ∑ c ∈ t, (s ∩ W.B c).card := by
  simp only [← filter_mem_eq_inter, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun l _ => ?_
  by_cases h : l ∈ W.B c
  · simp [h, W.bs h]
  · have h' : c ∉ W.B l := fun h'' => h (W.bs h'')
    simp [h, h']

theorem univ_part {x y : Fin 14} : W.pagesOf x y ∪ W.cOf x y ∪ W.lOf x y = univ := by
  ext v; simp only [mem_union, mem_univ, iff_true]
  rcases W.part (x := x) (y := y) v with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

theorem sum_part {x y : Fin 14} (f : Fin 14 → ℕ) :
    ∑ w, f w = ∑ w ∈ W.pagesOf x y, f w + ∑ w ∈ W.cOf x y, f w + ∑ w ∈ W.lOf x y, f w := by
  have d1 : Disjoint (W.pagesOf x y) (W.cOf x y) := disjoint_iff_inter_eq_empty.2 W.pc_disj
  have d2 : Disjoint (W.pagesOf x y ∪ W.cOf x y) (W.lOf x y) := by
    rw [disjoint_left]
    intro v hv hl
    rcases mem_union.1 hv with h | h
    · exact W.pl_disj h hl
    · exact W.cl_disj h hl
  rw [← sum_union d1, ← sum_union d2, W.univ_part]

theorem i_count {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
    (hi : i ∉ W.col x ∧ i ∉ W.col y) :
    ∑ c ∈ W.cOf x y, (if i ∈ W.col c then 1 else 0) + ∑ l ∈ W.lOf x y, (if i ∈ W.col l then 1 else 0) = 3 := by
  have h := W.sum_part (x := x) (y := y) fun w => if i ∈ W.col w then 1 else 0
  have h6 : ∑ w, (if i ∈ W.col w then 1 else 0) = 6 := by
    rw [← card_filter]
    have e : univ.filter (fun w => i ∈ W.col w) = W.X i := by ext w; simp [W.mem_col]
    rw [e]; exact W.hX i
  have h3 : ∑ w ∈ W.pagesOf x y, (if i ∈ W.col w then 1 else 0) = 3 := by
    rw [sum_congr rfl fun p hp => ite_eq_left (W.pages_i hxy hi hp), sum_const, W.pages_card hxy hd]; rfl
  omega

theorem lb_sum {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
    (hi : i ∉ W.col x ∧ i ∉ W.col y) :
    ∑ l ∈ W.lOf x y, ((W.cOf x y ∩ W.B l).card + (if i ∈ W.col l then 1 else 0)) = 18 := by
  rw [sum_add_distrib, W.dc, sum_congr rfl fun c hc => W.cL hxy hd hi hc, sum_add_distrib, sum_const,
    W.cOf_card hxy hd]
  have := W.i_count hxy hd hi
  simp only [smul_eq_mul]
  omega

theorem lb_eq {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
    (hi : i ∉ W.col x ∧ i ∉ W.col y) {l : Fin 14} (hl : l ∈ W.lOf x y) :
    (W.cOf x y ∩ W.B l).card + (if i ∈ W.col l then 1 else 0) = 3 := by
  have hle : ∀ l ∈ W.lOf x y, (W.cOf x y ∩ W.B l).card + (if i ∈ W.col l then 1 else 0) ≤ 3 := by
    intro l hl
    obtain ⟨p, hp, hlp⟩ := W.l_page hxy hd hi hl
    have := W.lb_le hxy hi hl hp hlp
    omega
  have hs : ∑ l ∈ W.lOf x y, ((W.cOf x y ∩ W.B l).card + (if i ∈ W.col l then 1 else 0)) =
      ∑ l ∈ W.lOf x y, 3 := by
    rw [W.lb_sum hxy hd hi, sum_const, W.lOf_card hxy hd]; rfl
  exact (sum_eq_sum_iff_of_le hle).1 hs l hl

theorem l_tight {x y : Fin 14} (hxy : y ∈ W.B x) (hd : W.col x ∩ W.col y = ∅) {i : Fin 7}
    (hi : i ∉ W.col x ∧ i ∉ W.col y) :
    (∀ l ∈ W.lOf x y, ((W.cOf x y).filter fun c => l ∈ W.B c).card + (if i ∈ W.col l then 1 else 0) = 3) ∧
    (∀ l ∈ W.lOf x y, ((W.lOf x y).filter fun l' => l' ∈ W.B l).card = 3 + (if i ∈ W.col l then 1 else 0)) ∧
    (∀ l ∈ W.lOf x y, ∀ l' ∈ W.lOf x y, ∀ p ∈ W.pagesOf x y, l ∈ W.B p → l' ∈ W.B p → l' ∉ W.B l) := by
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl l' hl' p hp hlp hl'p hll' => ?_⟩
  · rw [W.symm_filter]; exact W.lb_eq hxy hd hi hl
  · have h7 := W.cnt3 (x := x) (y := y) l
    have h1 := W.l_one_page hxy hd hi hl
    rw [W.symm_filter] at h1
    have h3 := W.lb_eq hxy hd hi hl
    rw [filter_mem_eq_inter]
    omega
  · have h := W.lb_le hxy hi hl hp hlp
    have h3 := W.lb_eq hxy hd hi hl
    have h1 : 1 ≤ (W.lOf x y ∩ W.B l ∩ W.B p).card :=
      card_pos.2 ⟨l', mem_inter.2 ⟨mem_inter.2 ⟨hl', hll'⟩, hl'p⟩⟩
    omega

end Wit

theorem TG_length : No7D.TG.length = 1420 := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.No7
