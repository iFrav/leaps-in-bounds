module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.L2

open Finset

variable {n : ℕ} {α : Type*} (τ : Fin n → α)

def Sim (H : SimpleGraph (Fin n)) (i : ℕ) (j j' : Fin n) : Prop :=
  τ j = τ j' ∧ ∀ r : Fin n, r.val < i → (H.Adj r j ↔ H.Adj r j')

def CanonRow (H : SimpleGraph (Fin n)) (i : Fin n) : Prop :=
  ∀ j j' : Fin n, i < j → j < j' → Sim τ H i.val j j' → H.Adj i j → H.Adj i j'

def TypePres (σ : Equiv.Perm (Fin n)) : Prop := ∀ v, τ (σ v) = τ v

theorem typePres_one : TypePres τ (1 : Equiv.Perm (Fin n)) := fun _ => rfl

theorem typePres_mul {σ π : Equiv.Perm (Fin n)} (hσ : TypePres τ σ) (hπ : TypePres τ π) :
    TypePres τ (σ * π) := fun v => by rw [Equiv.Perm.coe_mul, Function.comp_apply, hσ (π v), hπ v]

abbrev rel (H : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) := H.comap σ

theorem rel_adj (H : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin n)) (u v : Fin n) :
    (rel H σ).Adj u v ↔ H.Adj (σ u) (σ v) := Iff.rfl

theorem rel_rel (H : SimpleGraph (Fin n)) (σ π : Equiv.Perm (Fin n)) : rel (rel H σ) π = rel H (σ * π) := by
  ext u v; rfl

theorem swap_adj_row {H : SimpleGraph (Fin n)} {i : ℕ} {j j' : Fin n} (hj : i ≤ j.val) (hj' : i ≤ j'.val)
    (hag : ∀ r : Fin n, r.val < i → (H.Adj r j ↔ H.Adj r j')) (r : Fin n) (hr : r.val < i) (a : Fin n) :
    (rel H (Equiv.swap j j')).Adj r a ↔ H.Adj r a := by
  have hrj : r ≠ j := fun h => by rw [h] at hr; omega
  have hrj' : r ≠ j' := fun h => by rw [h] at hr; omega
  rw [rel_adj, Equiv.swap_apply_of_ne_of_ne hrj hrj']
  by_cases haj : a = j
  · subst haj; rw [Equiv.swap_apply_left]; exact (hag r hr).symm
  · by_cases haj' : a = j'
    · subst haj'; rw [Equiv.swap_apply_right]; exact hag r hr
    · rw [Equiv.swap_apply_of_ne_of_ne haj haj']

theorem canonRow_swap {H : SimpleGraph (Fin n)} {i : ℕ} {j j' : Fin n} (hj : i ≤ j.val) (hj' : i ≤ j'.val)
    (hag : ∀ r : Fin n, r.val < i → (H.Adj r j ↔ H.Adj r j')) (r : Fin n) (hr : r.val < i) :
    CanonRow τ (rel H (Equiv.swap j j')) r ↔ CanonRow τ H r := by
  have key : ∀ r' : Fin n, r'.val ≤ r.val → ∀ a,
      ((rel H (Equiv.swap j j')).Adj r' a ↔ H.Adj r' a) := fun r' hr' a =>
    swap_adj_row hj hj' hag r' (by omega) a
  have hsim : ∀ a b, Sim τ (rel H (Equiv.swap j j')) r.val a b ↔ Sim τ H r.val a b := by
    intro a b
    unfold Sim
    refine and_congr Iff.rfl (forall_congr' fun r' => imp_congr_right fun hr' => ?_)
    rw [key r' (by omega) a, key r' (by omega) b]
  unfold CanonRow
  refine forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [hsim a b, key r le_rfl a, key r le_rfl b]

noncomputable def pot (H : SimpleGraph (Fin n)) (i : Fin n) : ℕ :=
  ∑ a : Fin n, @ite _ (i < a ∧ H.Adj i a) (Classical.propDecidable _) (n - a.val) 0

theorem pot_swap_lt {H : SimpleGraph (Fin n)} {i j j' : Fin n} (hij : i < j) (hjj : j < j')
    (hadj : H.Adj i j) (hnadj : ¬ H.Adj i j') :
    pot (rel H (Equiv.swap j j')) i < pot H i := by
  classical
  have hij' : i < j' := lt_trans hij hjj
  have hne : j ≠ j' := ne_of_lt hjj
  have hi_j : i ≠ j := ne_of_lt hij
  have hi_j' : i ≠ j' := ne_of_lt hij'
  have hfix : (Equiv.swap j j') i = i := Equiv.swap_apply_of_ne_of_ne hi_j hi_j'

  unfold pot
  have hsplit : ∀ (f : Fin n → ℕ), ∑ a, f a = f j + f j' + ∑ a ∈ (univ.erase j).erase j', f a := by
    intro f
    rw [← Finset.add_sum_erase _ _ (mem_univ j), ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ j'⟩)]
    ring
  rw [hsplit, hsplit (fun a => @ite _ (i < a ∧ H.Adj i a) (Classical.propDecidable _) (n - a.val) 0)]
  have hrest : ∑ a ∈ (univ.erase j).erase j',
        @ite _ (i < a ∧ (rel H (Equiv.swap j j')).Adj i a) (Classical.propDecidable _) (n - a.val) 0 =
      ∑ a ∈ (univ.erase j).erase j', @ite _ (i < a ∧ H.Adj i a) (Classical.propDecidable _) (n - a.val) 0 := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have haj' : a ≠ j' := (mem_erase.1 ha).1
    have haj : a ≠ j := (mem_erase.1 (mem_erase.1 ha).2).1
    rw [rel_adj, hfix, Equiv.swap_apply_of_ne_of_ne haj haj']
  rw [hrest]
  have h1 : (rel H (Equiv.swap j j')).Adj i j ↔ False := by
    rw [rel_adj, hfix, Equiv.swap_apply_left]; exact iff_false_intro hnadj
  have h2 : (rel H (Equiv.swap j j')).Adj i j' := by
    rw [rel_adj, hfix, Equiv.swap_apply_right]; exact hadj
  simp only [h1, and_false, ite_false, h2, and_true, hij, hij', ite_true, hadj, hnadj]
  have : j.val < j'.val := hjj
  have : j'.val < n := j'.isLt
  omega

def CanonFrom (H : SimpleGraph (Fin n)) (i m : ℕ) : Prop :=
  ∀ r : Fin n, i ≤ r.val → r.val < m → CanonRow τ H r

def Keeps (H : SimpleGraph (Fin n)) (m : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  TypePres τ σ ∧ (∀ v : Fin n, v.val ≤ m → σ v = v) ∧ ∀ r : Fin n, r.val < m → ∀ a, ((rel H σ).Adj r a ↔ H.Adj r a)

theorem keeps_one (H : SimpleGraph (Fin n)) (m : ℕ) : Keeps τ H m 1 :=
  ⟨typePres_one τ, fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩

theorem keeps_mul {H : SimpleGraph (Fin n)} {m : ℕ} {σ π : Equiv.Perm (Fin n)} (hσ : Keeps τ H m σ)
    (hπ : Keeps τ (rel H σ) m π) : Keeps τ H m (σ * π) := by
  refine ⟨typePres_mul τ hσ.1 hπ.1, fun v hv => ?_, fun r hr a => ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hπ.2.1 v hv, hσ.2.1 v hv]
  · rw [← rel_rel]; exact (hπ.2.2 r hr a).trans (hσ.2.2 r hr a)

theorem row_step (H : SimpleGraph (Fin n)) (i : ℕ) (m : Fin n) (hH : CanonFrom τ H i m.val) :
    ∃ σ : Equiv.Perm (Fin n), Keeps τ H m.val σ ∧ CanonFrom τ (rel H σ) i (m.val + 1) := by
  classical
  induction hp : pot H m using Nat.strong_induction_on generalizing H with
  | _ p ih =>
  by_cases hrow : CanonRow τ H m
  · refine ⟨1, keeps_one τ H m.val, fun r hr1 hr2 => ?_⟩
    have : rel H 1 = H := by ext u v; rfl
    rw [this]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr2 with hr | hr
    · exact hH r hr1 hr
    · have : r = m := Fin.ext hr
      subst this; exact hrow
  · simp only [CanonRow, not_forall, exists_prop] at hrow
    obtain ⟨j, j', hij, hjj, ⟨hτ, hag⟩, hadj, hnadj⟩ := hrow
    have hj : m.val ≤ j.val := le_of_lt hij
    have hj' : m.val ≤ j'.val := le_of_lt (lt_trans hij hjj)
    set H' := rel H (Equiv.swap j j')
    have hH' : CanonFrom τ H' i m.val := fun r hr1 hr2 => (canonRow_swap τ hj hj' hag r hr2).2 (hH r hr1 hr2)
    have hlt : pot H' m < p := hp ▸ pot_swap_lt hij hjj hadj hnadj
    obtain ⟨σ, hσ, hcan⟩ := ih _ hlt H' hH' rfl
    have hsw : Keeps τ H m.val (Equiv.swap j j') := by
      refine ⟨fun v => ?_, fun v hv => ?_, fun r hr a => swap_adj_row hj hj' hag r hr a⟩
      · by_cases hvj : v = j
        · subst hvj; rw [Equiv.swap_apply_left]; exact hτ.symm
        · by_cases hvj' : v = j'
          · subst hvj'; rw [Equiv.swap_apply_right]; exact hτ
          · rw [Equiv.swap_apply_of_ne_of_ne hvj hvj']
      · have h1 : v ≠ j := fun h => by subst h; exact absurd hij (not_lt.2 (Fin.le_iff_val_le_val.2 hv))
        have h2 : v ≠ j' := fun h => by
          subst h; exact absurd (lt_trans hij hjj) (not_lt.2 (Fin.le_iff_val_le_val.2 hv))
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
    refine ⟨Equiv.swap j j' * σ, keeps_mul τ hsw ?_, ?_⟩
    · refine ⟨hσ.1, fun v hv => hσ.2.1 v hv, fun r hr a => hσ.2.2 r hr a⟩
    · rw [← rel_rel]; exact hcan

theorem exists_canon_from (H : SimpleGraph (Fin n)) (i : ℕ) :
    ∃ σ : Equiv.Perm (Fin n), TypePres τ σ ∧ (∀ v : Fin n, v.val < i → σ v = v) ∧
      (∀ r : Fin n, r.val < i → ∀ a, ((rel H σ).Adj r a ↔ H.Adj r a)) ∧ CanonFrom τ (rel H σ) i n := by
  suffices h : ∀ t, ∃ σ : Equiv.Perm (Fin n), TypePres τ σ ∧ (∀ v : Fin n, v.val < i → σ v = v) ∧
      (∀ r : Fin n, r.val < i → ∀ a, ((rel H σ).Adj r a ↔ H.Adj r a)) ∧ CanonFrom τ (rel H σ) i (i + t) by
    obtain ⟨σ, h1, h2, h3, h4⟩ := h n
    exact ⟨σ, h1, h2, h3, fun r hr1 hr2 => h4 r hr1 (by omega)⟩
  intro t
  induction t with
  | zero => exact ⟨1, typePres_one τ, fun _ _ => rfl, fun _ _ _ => Iff.rfl, fun r h1 h2 => absurd h2 (by omega)⟩
  | succ t ih =>
    obtain ⟨σ, hσ1, hσ2, hσ3, hcan⟩ := ih
    by_cases hm : i + t < n
    · obtain ⟨π, ⟨hπ1, hπ2, hπ3⟩, hcan'⟩ := row_step τ (rel H σ) i ⟨i + t, hm⟩ hcan
      refine ⟨σ * π, typePres_mul τ hσ1 hπ1, fun v hv => ?_, fun r hr a => ?_, ?_⟩
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hπ2 v (by simp; omega), hσ2 v hv]
      · rw [← rel_rel]; exact (hπ3 r (by simp; omega) a).trans (hσ3 r hr a)
      · rw [← rel_rel]; exact fun r h1 h2 => hcan' r h1 (by simpa [Nat.add_assoc] using h2)
    · exact ⟨σ, hσ1, hσ2, hσ3, fun r h1 h2 => hcan r h1 (by have := r.isLt; omega)⟩

theorem exists_canon (H : SimpleGraph (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), TypePres τ σ ∧ CanonFrom τ (rel H σ) 0 n := by
  obtain ⟨σ, h1, -, -, h4⟩ := exists_canon_from τ H 0
  exact ⟨σ, h1, h4⟩

end LeapsInBounds.Proofs.BookRamsey4722.L2
