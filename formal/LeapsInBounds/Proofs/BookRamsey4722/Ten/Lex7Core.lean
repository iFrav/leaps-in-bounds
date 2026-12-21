module

public import Mathlib.Tactic
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Combinatorics.SimpleGraph.Finite

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Lex7

open Finset

set_option linter.concreteInstances false

structure Core (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] : Prop where
  deg : ∀ v, (G.neighborFinset v).card = 10
  red : ∀ a b, G.Adj a b → (G.neighborFinset a ∩ G.neighborFinset b).card = 3
  blue : ∀ a b, a ≠ b → ¬ G.Adj a b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 6
  k4 : ∀ v a b c, G.Adj v a → G.Adj v b → G.Adj v c → G.Adj a b → G.Adj b c → G.Adj c a → False
  w4 : ∀ v a b c d, G.Adj v a → G.Adj v b → G.Adj v c → G.Adj v d →
    G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False

variable {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]

local notation "N" => G.neighborFinset

theorem mN {a b : Fin 22} : b ∈ N a ↔ G.Adj a b := SimpleGraph.mem_neighborFinset _ _ _

def Tof (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (r : Fin 22) : Finset (Fin 22) :=
  univ.filter fun w => w ≠ r ∧ ¬ G.Adj r w

def Mof (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (r w : Fin 22) : Finset (Fin 22) :=
  G.neighborFinset r ∩ G.neighborFinset w

theorem mT {r w : Fin 22} : w ∈ Tof G r ↔ w ≠ r ∧ ¬ G.Adj r w := by simp [Tof]

theorem dc {s t : Finset (Fin 22)} (p : Fin 22 → Fin 22 → Prop) [DecidableRel p] :
    ∑ a ∈ s, (t.filter (p a)).card = ∑ b ∈ t, (s.filter fun a => p a b).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := p)

theorem inter_filter (A : Finset (Fin 22)) (x : Fin 22) : N x ∩ A = A.filter (G.Adj x) := by
  ext z; simp [and_comm]

theorem inter_filter' (A : Finset (Fin 22)) (x : Fin 22) : N x ∩ A = A.filter (fun z => G.Adj z x) := by
  ext z; simp [and_comm, G.adj_comm]

theorem card_sdiff' (s t : Finset (Fin 22)) : (s \ t).card + (s ∩ t).card = s.card :=
  card_sdiff_add_card_inter s t

theorem dcN (s t : Finset (Fin 22)) : ∑ a ∈ s, (N a ∩ t).card = ∑ b ∈ t, (N b ∩ s).card := by
  rw [sum_congr rfl fun a _ => congrArg card (inter_filter t a), dc (s := s) (t := t) (fun a b => G.Adj a b)]
  exact sum_congr rfl fun b _ => congrArg card (inter_filter' s b).symm

variable (hC : Core G)
include hC

theorem card_T (r : Fin 22) : (Tof G r).card = 11 := by
  have e : Tof G r = (univ \ N r).erase r := by
    ext w; simp [Tof]
  have h1 : r ∈ univ \ N r := by simp
  rw [e, card_erase_of_mem h1]
  have := card_sdiff' univ (N r)
  rw [univ_inter, card_univ, Fintype.card_fin, hC.deg r] at this
  omega

theorem card_NT {r x : Fin 22} (hx : G.Adj r x) : (N x ∩ Tof G r).card = 6 := by
  have e : N x ∩ Tof G r = (N x \ N r).erase r := by
    ext w; simp only [mem_inter, mem_erase, mem_sdiff, mT, mN]; tauto
  have h1 : r ∈ N x \ N r := by simp [hx.symm]
  rw [e, card_erase_of_mem h1]
  have := card_sdiff' (N x) (N r)
  rw [inter_comm, hC.red r x hx, hC.deg x] at this
  omega

theorem card_edge_T {r x y : Fin 22} (hx : G.Adj r x) (hy : G.Adj r y) (hxy : G.Adj x y) :
    ((N x ∩ N y) ∩ Tof G r).card = 2 := by
  have e : (N x ∩ N y) ∩ Tof G r = (N x ∩ N y).erase r := by
    ext z
    simp only [mem_inter, mem_erase, mT, mN]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, -⟩; exact ⟨h3, h1, h2⟩
    · rintro ⟨h3, h1, h2⟩
      exact ⟨⟨h1, h2⟩, h3, fun hz => hC.k4 r x y z hx hy hz hxy h2 h1.symm⟩
  have h1 : r ∈ N x ∩ N y := by simp [hx.symm, hy.symm]
  rw [e, card_erase_of_mem h1, hC.red x y hxy]

theorem le_one {r w x : Fin 22} (hw : w ∈ Tof G r) (hx : x ∈ Mof G r w) : (N x ∩ Mof G r w).card ≤ 1 := by
  rw [card_le_one]
  intro t ht t' ht'
  by_contra hne
  simp only [Mof, mem_inter, mN] at hx ht ht'
  have hrw := (mT.1 hw).1
  exact hC.w4 x r t w t' hx.1.symm ht.1 hx.2.symm ht'.1 ht.2.1 ht.2.2.symm ht'.2.2 ht'.2.1.symm (Ne.symm hrw) hne

theorem sum_M (r : Fin 22) : ∑ w ∈ Tof G r, (Mof G r w).card = 60 := by
  have e : ∀ w, Mof G r w = (N r).filter (fun x => G.Adj w x) := by
    intro w; ext x; simp [Mof]
  simp only [e]
  rw [dc (s := Tof G r) (t := N r) (fun w x => G.Adj w x)]
  have : ∀ x ∈ N r, ((Tof G r).filter fun w => G.Adj w x).card = 6 := by
    intro x hx
    rw [← inter_filter', card_NT hC (mN.1 hx)]
  rw [sum_congr rfl this, sum_const, hC.deg r]; rfl

theorem sum_MM (r : Fin 22) : ∑ w ∈ Tof G r, ∑ x ∈ Mof G r w, (N x ∩ Mof G r w).card = 60 := by
  let f : Fin 22 → Fin 22 → Fin 22 → ℕ := fun w x y => if G.Adj w x ∧ G.Adj w y ∧ G.Adj x y then 1 else 0
  have h1 : ∀ w, ∑ x ∈ Mof G r w, (N x ∩ Mof G r w).card = ∑ x ∈ N r, ∑ y ∈ N r, f w x y := by
    intro w
    have : ∀ x ∈ N r, ∑ y ∈ N r, f w x y = if G.Adj w x then (N x ∩ Mof G r w).card else 0 := by
      intro x _
      by_cases hwx : G.Adj w x
      · simp only [f, hwx, true_and, ite_true]
        rw [sum_boole, Nat.cast_id]
        apply congrArg; ext y; simp [Mof, and_comm, and_assoc]
      · simp [f, hwx]
    rw [sum_congr rfl this, ← sum_filter]
    congr 1; ext x; simp [Mof]
  have h2 : ∀ x ∈ N r, ∀ y ∈ N r, ∑ w ∈ Tof G r, f w x y = if G.Adj x y then 2 else 0 := by
    intro x hx y hy
    by_cases hxy : G.Adj x y
    · simp only [f, hxy, and_true, ite_true]
      rw [sum_boole, Nat.cast_id, ← card_edge_T hC (mN.1 hx) (mN.1 hy) hxy]
      apply congrArg; ext w; simp only [mem_filter, mem_inter, mN, G.adj_comm]; tauto
    · simp [f, hxy]
  rw [sum_congr rfl fun w _ => h1 w, sum_comm]
  rw [sum_congr rfl fun x _ => sum_comm]
  rw [sum_congr rfl fun x hx => sum_congr rfl fun y hy => h2 x hx y hy]
  have h3 : ∀ x ∈ N r, ∑ y ∈ N r, (if G.Adj x y then 2 else 0) = 6 := by
    intro x hx
    rw [← sum_filter, sum_const, ← inter_filter, inter_comm, hC.red r x (mN.1 hx)]; rfl
  rw [sum_congr rfl h3, sum_const, hC.deg r]; rfl

theorem pm {r w x : Fin 22} (hw : w ∈ Tof G r) (hx : x ∈ Mof G r w) : (N x ∩ Mof G r w).card = 1 := by
  have hle : ∀ w ∈ Tof G r, ∑ x ∈ Mof G r w, (N x ∩ Mof G r w).card ≤ ∑ x ∈ Mof G r w, 1 :=
    fun w hw => sum_le_sum fun x hx => le_one hC hw hx
  have heq : ∑ w ∈ Tof G r, ∑ x ∈ Mof G r w, (N x ∩ Mof G r w).card =
      ∑ w ∈ Tof G r, ∑ x ∈ Mof G r w, 1 := by
    rw [sum_MM hC]; simp only [sum_const, smul_eq_mul, mul_one]; rw [sum_M hC]
  have h1 := (sum_eq_sum_iff_of_le hle).1 heq w hw
  exact (sum_eq_sum_iff_of_le fun x hx => le_one hC hw hx).1 h1 x hx

omit hC in

theorem pm_even : ∀ (n : ℕ) (A : Finset (Fin 22)), A.card = n → (∀ x ∈ A, (N x ∩ A).card = 1) → Even n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA h
  rcases A.eq_empty_or_nonempty with he | ⟨a, ha⟩
  · rw [he, card_empty] at hA; subst hA; exact ⟨0, rfl⟩
  obtain ⟨b, hb⟩ := card_eq_one.1 (h a ha)
  have hbN : b ∈ N a ∩ A := by rw [hb]; exact mem_singleton_self b
  rw [mem_inter, mN] at hbN
  have hab : a ≠ b := fun e => G.irrefl (e ▸ hbN.1 : G.Adj b b)
  have hba : N b ∩ A = {a} := by
    obtain ⟨c, hc⟩ := card_eq_one.1 (h b hbN.2)
    have : a ∈ N b ∩ A := by rw [mem_inter, mN]; exact ⟨hbN.1.symm, ha⟩
    rw [hc] at this ⊢; rw [mem_singleton.1 this]
  have hbA' : b ∈ A.erase a := mem_erase.2 ⟨Ne.symm hab, hbN.2⟩
  have hA' : ((A.erase a).erase b).card = n - 2 := by
    rw [card_erase_of_mem hbA', card_erase_of_mem ha, hA]; omega
  have hn : 2 ≤ n := by
    have := card_le_card (show ({a, b} : Finset (Fin 22)) ⊆ A by
      intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl; exacts [ha, hbN.2])
    rw [card_pair hab] at this; omega
  have hpm : ∀ x ∈ (A.erase a).erase b, (N x ∩ (A.erase a).erase b).card = 1 := by
    intro x hx
    rw [mem_erase, mem_erase] at hx
    obtain ⟨hxb, hxa, hxA⟩ := hx
    have e : N x ∩ (A.erase a).erase b = N x ∩ A := by
      ext z; simp only [mem_inter, mem_erase, mN]
      constructor
      · rintro ⟨h1, -, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun hz => ?_, fun hz => ?_, h2⟩
        · rw [hz] at h1
          have : x ∈ N b ∩ A := by rw [mem_inter, mN]; exact ⟨h1.symm, hxA⟩
          rw [hba] at this; exact hxa (mem_singleton.1 this)
        · rw [hz] at h1
          have : x ∈ N a ∩ A := by rw [mem_inter, mN]; exact ⟨h1.symm, hxA⟩
          rw [hb] at this; exact hxb (mem_singleton.1 this)
    rw [e]; exact h x hxA
  have := ih (n - 2) (by omega) _ hA' hpm
  rw [show n = (n - 2) + 2 by omega]; exact this.add even_two

theorem M_le6 {r w : Fin 22} (hw : w ∈ Tof G r) : (Mof G r w).card ≤ 6 :=
  hC.blue r w (Ne.symm (mT.1 hw).1) (mT.1 hw).2

theorem six_count (r : Fin 22) : 8 ≤ ((Tof G r).filter fun w => (Mof G r w).card = 6).card := by
  have hb : ∀ w ∈ Tof G r, (Mof G r w).card ≤ 4 + (if (Mof G r w).card = 6 then 2 else 0) := by
    intro w hw
    have h6 := M_le6 hC hw
    obtain ⟨k, hk⟩ := pm_even _ (Mof G r w) rfl (fun x hx => pm hC hw hx)
    split_ifs with h <;> omega
  have := sum_le_sum hb
  rw [sum_M hC, sum_add_distrib, sum_const, card_T hC, ← sum_filter, sum_const] at this
  simp only [smul_eq_mul] at this
  omega

theorem compl_indep {r : Fin 22} {R : Finset (Fin 22)} (hR : R ⊆ N r) (h6 : R.card = 6)
    (hpm : ∀ x ∈ R, (N x ∩ R).card = 1) : ∀ a ∈ N r \ R, N a ∩ (N r \ R) = ∅ := by
  have hQ : (N r \ R).card = 4 := by
    have := card_sdiff' (N r) R; rw [inter_eq_right.2 hR, hC.deg r, h6] at this; omega
  have split : ∀ z, (N z ∩ R).card + (N z ∩ (N r \ R)).card = (N z ∩ N r).card := by
    intro z
    rw [← card_union_of_disjoint]
    · congr 1; ext y; simp only [mem_union, mem_inter, mem_sdiff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2, -⟩); exacts [⟨h1, hR h2⟩, ⟨h1, h2⟩]
      · rintro ⟨h1, h2⟩; by_cases h3 : y ∈ R; exacts [Or.inl ⟨h1, h3⟩, Or.inr ⟨h1, h2, h3⟩]
    · rw [disjoint_left]; intro y h1 h2
      rw [mem_inter] at h1; rw [mem_inter, mem_sdiff] at h2; exact h2.2.2 h1.2
  have hred3 : ∀ y, G.Adj r y → (N y ∩ N r).card = 3 := fun y h => by rw [inter_comm]; exact hC.red r y h
  have hRQ : ∀ x ∈ R, (N x ∩ (N r \ R)).card = 2 := by
    intro x hx; have := split x
    rw [hpm x hx, hred3 x (mN.1 (hR hx))] at this; omega
  have hdc : ∑ x ∈ R, (N x ∩ (N r \ R)).card = ∑ y ∈ N r \ R, (N y ∩ R).card := dcN R (N r \ R)
  have h12 : ∑ y ∈ N r \ R, (N y ∩ R).card = 12 := by
    rw [← hdc, sum_congr rfl hRQ, sum_const, h6]; rfl
  have h3 : ∑ y ∈ N r \ R, ((N y ∩ R).card + (N y ∩ (N r \ R)).card) = 12 := by
    rw [sum_congr rfl fun y hy => (split y).trans (hred3 y (mN.1 (mem_sdiff.1 hy).1)), sum_const, hQ]; rfl
  rw [sum_add_distrib, h12] at h3
  have h0 : ∑ y ∈ N r \ R, (N y ∩ (N r \ R)).card = 0 := by omega
  intro a ha
  exact card_eq_zero.1 ((sum_eq_zero_iff.1 h0) a ha)

def Ind4 (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (r : Fin 22) : Finset (Finset (Fin 22)) :=
  (G.neighborFinset r).powerset.filter fun Q => Q.card = 4 ∧ ∀ a ∈ Q, G.neighborFinset a ∩ Q = ∅

def Wof (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (r x : Fin 22) : Finset (Fin 22) :=
  (G.neighborFinset r \ G.neighborFinset x).erase x

omit hC in
theorem mW {r x y : Fin 22} : y ∈ Wof G r x ↔ y ≠ x ∧ G.Adj r y ∧ ¬ G.Adj x y := by
  simp [Wof]

theorem card_W {r x : Fin 22} (hx : G.Adj r x) : (Wof G r x).card = 6 := by
  have h1 : x ∈ N r \ N x := by simp [hx]
  rw [Wof, card_erase_of_mem h1]
  have := card_sdiff' (N r) (N x)
  rw [hC.red r x hx, hC.deg r] at this; omega

theorem W_one {r x : Fin 22} (hx : G.Adj r x) : ∀ y ∈ Wof G r x, (N y ∩ (N x ∩ N r)).card = 1 := by
  have hle : ∀ y ∈ Wof G r x, (N y ∩ (N x ∩ N r)).card ≤ 1 := by
    intro y hy
    rw [mW] at hy
    rw [card_le_one]
    intro b hb d hd
    by_contra hne
    simp only [mem_inter, mN] at hb hd
    exact hC.w4 r x b y d hx hb.2.2 hy.2.1 hd.2.2 hb.2.1 hb.1.symm hd.1 hd.2.1.symm (Ne.symm hy.1) hne
  have hA : ∀ a ∈ N x ∩ N r, (N a ∩ Wof G r x).card = 2 := by
    intro a ha
    rw [mem_inter, mN, mN] at ha
    have e : N a ∩ Wof G r x = (N a ∩ N r).erase x := by
      ext z; simp only [mem_inter, mem_erase, mW, mN]
      constructor
      · rintro ⟨h1, h2, h3, -⟩; exact ⟨h2, h1, h3⟩
      · rintro ⟨h2, h1, h3⟩
        exact ⟨h1, h2, h3, fun hxz => hC.k4 r x a z hx ha.2 h3 ha.1 h1 hxz.symm⟩
    have hxm : x ∈ N a ∩ N r := by simp [ha.1.symm, hx]
    rw [e, card_erase_of_mem hxm, inter_comm, hC.red r a ha.2]
  have hsum : ∑ y ∈ Wof G r x, (N y ∩ (N x ∩ N r)).card = ∑ y ∈ Wof G r x, 1 := by
    have e1 : ∑ y ∈ Wof G r x, (N y ∩ (N x ∩ N r)).card = ∑ a ∈ N x ∩ N r, (N a ∩ Wof G r x).card :=
      dcN _ _
    rw [e1, sum_congr rfl hA, sum_const, hC.red x r hx.symm, sum_const, card_W hC hx]; rfl
  exact fun y hy => by
    have := (sum_eq_sum_iff_of_le hle).1 hsum y hy; exact this

theorem W_two {r x : Fin 22} (hx : G.Adj r x) : ∀ y ∈ Wof G r x, (N y ∩ Wof G r x).card = 2 := by
  intro y hy
  have hy' := mW.1 hy
  have e : (N y ∩ (N x ∩ N r)) ∪ (N y ∩ Wof G r x) = N y ∩ N r := by
    ext z; simp only [mem_union, mem_inter, mW, mN]
    constructor
    · rintro (⟨h1, -, h2⟩ | ⟨h1, -, h2, -⟩); exacts [⟨h1, h2⟩, ⟨h1, h2⟩]
    · rintro ⟨h1, h2⟩
      by_cases hz : z = x
      · exact absurd (hz ▸ h1 : G.Adj y x).symm hy'.2.2
      by_cases hxz : G.Adj x z
      exacts [Or.inl ⟨h1, hxz, h2⟩, Or.inr ⟨h1, hz, h2, hxz⟩]
  have hd : Disjoint (N y ∩ (N x ∩ N r)) (N y ∩ Wof G r x) := by
    rw [disjoint_left]; intro z h1 h2
    simp only [mem_inter, mW, mN] at h1 h2; exact h2.2.2.2 h1.2.1
  have := card_union_of_disjoint hd
  rw [e, W_one hC hx y hy, inter_comm, hC.red r y hy'.2.1] at this; omega

def Tri (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (r x : Fin 22) : Finset (Finset (Fin 22)) :=
  (Wof G r x).powerset.filter fun J => J.card = 3 ∧ ∀ a ∈ J, G.neighborFinset a ∩ J = ∅

theorem card_Tri {r x : Fin 22} (hx : G.Adj r x) : (Tri G r x).card ≤ 2 := by
  rcases (Tri G r x).eq_empty_or_nonempty with he | ⟨I, hI⟩
  · rw [he]; simp
  simp only [Tri, mem_filter, mem_powerset] at hI
  obtain ⟨hIW, hI3, hIi⟩ := hI
  set W := Wof G r x
  have hW6 : W.card = 6 := card_W hC hx
  have hWI : (W \ I).card = 3 := by
    have := card_sdiff' W I; rw [inter_eq_right.2 hIW, hW6, hI3] at this; omega

  have hy : ∀ y ∈ I, (N y ∩ (W \ I)).card = 2 := by
    intro y hyI
    have e : N y ∩ (W \ I) = N y ∩ W := by
      ext z; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, h2, fun hz => ?_⟩
        have : z ∈ N y ∩ I := mem_inter.2 ⟨h1, hz⟩
        rw [hIi y hyI] at this; exact absurd this (notMem_empty z)
    rw [e]; exact W_two hC hx y (hIW hyI)
  have hzI : ∀ z ∈ W \ I, N z ∩ I = N z ∩ W := by
    have hle : ∀ z ∈ W \ I, (N z ∩ I).card ≤ 2 := fun z hz =>
      (card_le_card (inter_subset_inter_left hIW)).trans (W_two hC hx z (mem_sdiff.1 hz).1).le
    have hs : ∑ z ∈ W \ I, (N z ∩ I).card = ∑ z ∈ W \ I, 2 := by
      have e1 : ∑ z ∈ W \ I, (N z ∩ I).card = ∑ y ∈ I, (N y ∩ (W \ I)).card := dcN _ _
      rw [e1, sum_congr rfl hy, sum_const, sum_const, hI3, hWI]
    intro z hzm
    have h2 := (sum_eq_sum_iff_of_le hle).1 hs z hzm
    refine eq_of_subset_of_card_le (inter_subset_inter_left hIW) ?_
    rw [h2, W_two hC hx z (mem_sdiff.1 hzm).1]

  have hsub : Tri G r x ⊆ {I, W \ I} := by
    intro J hJ
    simp only [Tri, mem_filter, mem_powerset] at hJ
    obtain ⟨hJW, hJ3, hJi⟩ := hJ
    have hsplit : (J ∩ I).card + (J \ I).card = 3 := by
      have := card_sdiff' J I; omega
    have key : J ⊆ I ∨ J ⊆ W \ I := by
      by_contra hne
      obtain ⟨hne1, hne2⟩ := not_or.1 hne
      obtain ⟨⟨c, hcJ, hcI⟩, ⟨a, haJ, haWI⟩⟩ := And.intro (not_subset.1 hne1) (not_subset.1 hne2)
      have haI : a ∈ I := by
        by_contra h; exact haWI (mem_sdiff.2 ⟨hJW haJ, h⟩)
      have hcW : c ∈ W \ I := mem_sdiff.2 ⟨hJW hcJ, hcI⟩
      by_cases h2 : 2 ≤ (J ∩ I).card
      ·
        have hs : N c ∩ W ⊆ I \ J := by
          intro z hz
          rw [← hzI c hcW] at hz
          refine mem_sdiff.2 ⟨(mem_inter.1 hz).2, fun hzJ => ?_⟩
          have : z ∈ N c ∩ J := mem_inter.2 ⟨(mem_inter.1 hz).1, hzJ⟩
          rw [hJi c hcJ] at this; exact absurd this (notMem_empty z)
        have := card_le_card hs
        have h3 := card_sdiff' I J
        rw [inter_comm] at h3
        rw [W_two hC hx c (mem_sdiff.1 hcW).1] at this; omega
      ·
        have hs : N a ∩ W ⊆ (W \ I) \ (J \ I) := by
          intro z hz
          have hz' : z ∈ N a ∩ (W \ I) := by
            rw [mem_inter] at hz ⊢
            refine ⟨hz.1, mem_sdiff.2 ⟨hz.2, fun hzI => ?_⟩⟩
            have : z ∈ N a ∩ I := mem_inter.2 ⟨hz.1, hzI⟩
            rw [hIi a haI] at this; exact absurd this (notMem_empty z)
          refine mem_sdiff.2 ⟨(mem_inter.1 hz').2, fun hzJ => ?_⟩
          have : z ∈ N a ∩ J := mem_inter.2 ⟨(mem_inter.1 hz').1, (mem_sdiff.1 hzJ).1⟩
          rw [hJi a haJ] at this; exact absurd this (notMem_empty z)
        have := card_le_card hs
        have hsub' : J \ I ⊆ W \ I := sdiff_subset_sdiff hJW (le_refl I)
        rw [card_sdiff_of_subset hsub', hWI, W_two hC hx a (hJW haJ)] at this; omega
    rcases key with h | h
    · rw [eq_of_subset_of_card_le h (by rw [hI3, hJ3])]; simp
    · rw [eq_of_subset_of_card_le h (by rw [hWI, hJ3])]; simp
  exact (card_le_card hsub).trans (card_insert_le _ _)

theorem card_Ind4 (r : Fin 22) : (Ind4 G r).card ≤ 5 := by
  have hx : ∀ x ∈ N r, ((Ind4 G r).filter fun Q => x ∈ Q).card ≤ 2 := by
    intro x hxr
    refine le_trans (card_le_card_of_injOn (fun Q => Q.erase x) ?_ ?_) (card_Tri hC (mN.1 hxr))
    · intro Q hQ
      rw [mem_coe, mem_filter] at hQ
      simp only [Ind4, mem_filter, mem_powerset] at hQ
      obtain ⟨⟨hQr, hQ4, hQi⟩, hxQ⟩ := hQ
      rw [mem_coe]
      simp only [Tri, mem_filter, mem_powerset]
      refine ⟨fun z hz => ?_, by rw [card_erase_of_mem hxQ, hQ4], fun a ha => ?_⟩
      · rw [mem_erase] at hz
        refine mW.2 ⟨hz.1, mN.1 (hQr hz.2), fun hxz => ?_⟩
        have : z ∈ N x ∩ Q := mem_inter.2 ⟨mN.2 hxz, hz.2⟩
        rw [hQi x hxQ] at this; exact absurd this (notMem_empty z)
      · exact subset_empty.1 (by
          rw [← hQi a (mem_of_mem_erase ha)]; exact inter_subset_inter_left (erase_subset x Q))
    · intro Q hQ Q' hQ' he
      rw [mem_coe, mem_filter] at hQ hQ'
      rw [← insert_erase hQ.2, ← insert_erase hQ'.2]
      exact congrArg (insert x) he
  have hdc : ∑ Q ∈ Ind4 G r, ((N r).filter fun x => x ∈ Q).card =
      ∑ x ∈ N r, ((Ind4 G r).filter fun Q => x ∈ Q).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (r := fun Q x => x ∈ Q)
  have hQ : ∀ Q ∈ Ind4 G r, ((N r).filter fun x => x ∈ Q).card = 4 := by
    intro Q hQ
    simp only [Ind4, mem_filter, mem_powerset] at hQ
    rw [filter_mem_eq_inter, inter_eq_right.2 hQ.1, hQ.2.1]
  rw [sum_congr rfl hQ, sum_const] at hdc
  have := sum_le_sum hx
  rw [← hdc, sum_const, hC.deg r] at this
  simp only [smul_eq_mul] at this; omega

theorem collide (r : Fin 22) : ∃ w ∈ Tof G r, ∃ w' ∈ Tof G r, w ≠ w' ∧ Mof G r w = Mof G r w' ∧
    (Mof G r w).card = 6 := by
  have hM : ∀ w, Mof G r w ⊆ N r := fun w => inter_subset_left
  have hc : (Ind4 G r).card < ((Tof G r).filter fun w => (Mof G r w).card = 6).card := by
    have := card_Ind4 hC r; have := six_count hC r; omega
  obtain ⟨w, hw, w', hw', hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun w => N r \ Mof G r w) (by
      intro w hw
      rw [mem_coe, mem_filter] at hw
      rw [mem_coe]
      simp only [Ind4, mem_filter, mem_powerset]
      refine ⟨sdiff_subset, ?_, compl_indep hC inter_subset_left hw.2 (fun x hx => pm hC hw.1 hx)⟩
      have := card_sdiff' (N r) (Mof G r w)
      rw [inter_eq_right.2 (hM w), hC.deg r, hw.2] at this; omega)
  rw [mem_filter] at hw hw'
  refine ⟨w, hw.1, w', hw'.1, hne, ?_, hw.2⟩
  have : N r \ (N r \ Mof G r w) = N r \ (N r \ Mof G r w') := congrArg (fun A => N r \ A) he
  rw [Finset.sdiff_sdiff_eq_self (hM w), Finset.sdiff_sdiff_eq_self (hM w')] at this
  exact this

theorem kill {r z : Fin 22} {R : Finset (Fin 22)} (hR : R ⊆ N r) (h6 : R.card = 6)
    (hpm : ∀ x ∈ R, (N x ∩ R).card = 1) (hz : z ∈ Tof G r) (hzR : ∀ x ∈ R, ¬ G.Adj x z) :
    N r ∩ N z = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨y, hy⟩ := card_eq_one.1 (pm hC hz hx)
  have hy' : y ∈ N x ∩ Mof G r z := by rw [hy]; exact mem_singleton_self y
  simp only [Mof, mem_inter, mN] at hx hy'
  have hxQ : x ∈ N r \ R := mem_sdiff.2 ⟨mN.2 hx.1, fun h => hzR x h hx.2.symm⟩
  have hyQ : y ∈ N r \ R := mem_sdiff.2 ⟨mN.2 hy'.2.1, fun h => hzR y h hy'.2.2.symm⟩
  have : y ∈ N x ∩ (N r \ R) := mem_inter.2 ⟨mN.2 hy'.1, hyQ⟩
  rw [compl_indep hC hR h6 hpm x hxQ] at this; exact notMem_empty y this

theorem core_false : False := by
  obtain ⟨w, hw, w', hw', hne, he, h6⟩ := collide hC 0
  obtain ⟨hwv, hnvw⟩ := mT.1 hw
  obtain ⟨hw'v, hnvw'⟩ := mT.1 hw'
  have hpmR : ∀ x ∈ Mof G 0 w, (N x ∩ Mof G 0 w).card = 1 := fun x hx => pm hC hw hx
  have hRv : Mof G 0 w ⊆ N 0 := inter_subset_left
  have hRw : Mof G 0 w ⊆ N w := inter_subset_right
  have hRw' : Mof G 0 w ⊆ N w' := by rw [he]; exact inter_subset_right
  have hVW : N 0 ∩ N w = Mof G 0 w := rfl
  have hVW' : N 0 ∩ N w' = Mof G 0 w := he.symm
  generalize Mof G 0 w = R at hpmR hRv hRw hRw' hVW hVW' h6
  have hnww : ¬ G.Adj w w' := by
    intro h
    have := card_le_card (subset_inter hRw hRw')
    rw [hC.red w w' h, h6] at this; omega
  have hWW : N w ∩ N w' = R :=
    (eq_of_subset_of_card_le (subset_inter hRw hRw') (by rw [h6]; exact hC.blue w w' hne hnww)).symm

  have hB2 : (N 0 ∪ N w) ∩ N w' = R := by rw [union_inter_distrib_right, hVW', hWW, union_self]
  have hc1 : (N 0 ∪ N w).card = 14 := by
    have := card_union_add_card_inter (N 0) (N w); rw [hVW, h6, hC.deg, hC.deg] at this; omega
  have hcB0 : (N 0 ∪ N w ∪ N w').card = 18 := by
    have := card_union_add_card_inter (N 0 ∪ N w) (N w'); rw [hB2, h6, hc1, hC.deg] at this; omega

  have hroots : ∀ a ∈ ({0, w, w'} : Finset (Fin 22)), a ∉ N 0 ∪ N w ∪ N w' := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    simp only [mem_union, mN, not_or]
    rcases ha with rfl | rfl | rfl
    · exact ⟨⟨G.irrefl, fun h => hnvw h.symm⟩, fun h => hnvw' h.symm⟩
    · exact ⟨⟨hnvw, G.irrefl⟩, fun h => hnww h.symm⟩
    · exact ⟨⟨hnvw', hnww⟩, G.irrefl⟩
  have hc3 : ({0, w, w'} : Finset (Fin 22)).card = 3 := by
    rw [card_insert_of_notMem, card_pair hne]
    simp only [mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm hwv, Ne.symm hw'v⟩
  have hcB : (({0, w, w'} : Finset (Fin 22)) ∪ (N 0 ∪ N w ∪ N w')).card = 21 := by
    rw [card_union_of_disjoint (disjoint_left.2 hroots), hc3, hcB0]
  obtain ⟨z, hz⟩ : ∃ z, z ∉ ({0, w, w'} : Finset (Fin 22)) ∪ (N 0 ∪ N w ∪ N w') := by
    by_contra h
    simp only [not_exists, not_not] at h
    have := card_le_card (show (univ : Finset (Fin 22)) ⊆ _ from fun z _ => h z)
    rw [card_univ, Fintype.card_fin, hcB] at this; omega
  have hzB := hz
  rw [mem_union, not_or] at hz
  obtain ⟨hz3, hzB0⟩ := hz
  have hz3' := hz3
  simp only [mem_insert, mem_singleton, not_or] at hz3
  have hzB0' := hzB0
  simp only [mem_union, mN, not_or] at hzB0
  obtain ⟨⟨hzv, hzw⟩, hzw'⟩ := hzB0

  have hzR : ∀ x ∈ R, ¬ G.Adj x z := by
    intro x hx hxz
    have hxv := mN.1 (hRv hx); have hxw := mN.1 (hRw hx); have hxw' := mN.1 (hRw' hx)
    have c0 : (N x ∩ N 0).card = 3 := by rw [inter_comm]; exact hC.red 0 x hxv
    have c1 : (N x ∩ N w).card = 3 := by rw [inter_comm]; exact hC.red w x hxw
    have c2 : (N x ∩ N w').card = 3 := by rw [inter_comm]; exact hC.red w' x hxw'
    have hR1 : (N x ∩ R).card = 1 := hpmR x hx
    have e1 : (N x ∩ (N 0 ∪ N w)).card = 5 := by
      have := card_union_add_card_inter (N x ∩ N 0) (N x ∩ N w)
      rw [← inter_union_distrib_left, ← inter_inter_distrib_left, hVW, hR1, c0, c1] at this; omega
    have h7 : (N x ∩ (N 0 ∪ N w ∪ N w')).card = 7 := by
      have := card_union_add_card_inter (N x ∩ (N 0 ∪ N w)) (N x ∩ N w')
      rw [← inter_union_distrib_left, ← inter_inter_distrib_left, hB2, hR1, e1, c2] at this; omega
    have hU : (({0, w, w'} : Finset (Fin 22)) ∪ ((N x ∩ (N 0 ∪ N w ∪ N w')) ∪ {z})) ⊆ N x := by
      intro a ha
      simp only [mem_union, mem_insert, mem_singleton, mem_inter] at ha
      rcases ha with (rfl | rfl | rfl) | (⟨h, -⟩ | rfl)
      · exact mN.2 hxv.symm
      · exact mN.2 hxw.symm
      · exact mN.2 hxw'.symm
      · exact h
      · exact mN.2 hxz
    have hd1 : Disjoint (N x ∩ (N 0 ∪ N w ∪ N w')) {z} := by
      rw [disjoint_singleton_right, mem_inter, not_and_or]; exact Or.inr hzB0'
    have hd2 : Disjoint ({0, w, w'} : Finset (Fin 22)) ((N x ∩ (N 0 ∪ N w ∪ N w')) ∪ {z}) := by
      rw [disjoint_union_right]
      exact ⟨disjoint_left.2 fun a ha h => hroots a ha (mem_inter.1 h).2, disjoint_singleton_right.2 hz3'⟩
    have := card_le_card hU
    rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, hc3, h7, card_singleton, hC.deg x] at this
    omega

  have k1 : N 0 ∩ N z = ∅ := kill hC hRv h6 hpmR (mT.2 ⟨hz3.1, hzv⟩) hzR
  have k2 : N w ∩ N z = ∅ := kill hC hRw h6 hpmR (mT.2 ⟨hz3.2.1, hzw⟩) hzR
  have k3 : N w' ∩ N z = ∅ := kill hC hRw' h6 hpmR (mT.2 ⟨hz3.2.2, hzw'⟩) hzR

  have hall : insert z (({0, w, w'} : Finset (Fin 22)) ∪ (N 0 ∪ N w ∪ N w')) = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_insert_of_notMem hzB, hcB, card_univ, Fintype.card_fin]
  have hNz : N z = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    have ha' : a ∈ insert z (({0, w, w'} : Finset (Fin 22)) ∪ (N 0 ∪ N w ∪ N w')) := by
      rw [hall]; exact mem_univ a
    rw [mem_insert, mem_union] at ha'
    rcases ha' with rfl | h3 | hb
    · exact G.irrefl (mN.1 ha)
    · simp only [mem_insert, mem_singleton] at h3
      rcases h3 with rfl | rfl | rfl
      · exact hzv (mN.1 ha).symm
      · exact hzw (mN.1 ha).symm
      · exact hzw' (mN.1 ha).symm
    · simp only [mem_union] at hb
      rcases hb with (h | h) | h
      · have : a ∈ N 0 ∩ N z := mem_inter.2 ⟨h, ha⟩
        rw [k1] at this; exact notMem_empty a this
      · have : a ∈ N w ∩ N z := mem_inter.2 ⟨h, ha⟩
        rw [k2] at this; exact notMem_empty a this
      · have : a ∈ N w' ∩ N z := mem_inter.2 ⟨h, ha⟩
        rw [k3] at this; exact notMem_empty a this
  have := hC.deg z
  rw [hNz, card_empty] at this; omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Lex7
