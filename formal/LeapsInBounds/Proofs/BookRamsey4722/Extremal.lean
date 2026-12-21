module

public import LeapsInBounds.Proofs.BookRamsey4722.Basic

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722

open LeapsInBounds.Proofs.BookRamseyGen Finset

set_option linter.concreteInstances false

variable (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]

def omega (v : Fin 22) : ℤ := ∑ w, ar G v w * (10 - degR G w)

def V10 : Finset (Fin 22) := univ.filter fun v => degR G v = 10

def nd (d : ℤ) : ℤ := (#(univ.filter fun v => degR G v = d) : ℤ)

def IsExtremalRoot (u : Fin 22) : Prop := degR G u = 10 ∧ ∀ v, degR G v = 10 → omega G v ≤ omega G u

variable {G}

theorem exists_extremalRoot (h : ∃ v, degR G v = 10) : ∃ u, IsExtremalRoot G u := by
  obtain ⟨v, hv⟩ := h
  have hne : (V10 G).Nonempty := ⟨v, by simp [V10, hv]⟩
  obtain ⟨u, hu, hmax⟩ := exists_max_image (V10 G) (omega G) hne
  refine ⟨u, by simpa [V10] using hu, fun w hw => hmax w (by simp [V10, hw])⟩

theorem deg10_nbrs (hdeg : ∀ v, degR G v = 8 ∨ degR G v = 9 ∨ degR G v = 10) (w : Fin 22) (hw : degR G w ≠ 10) :
    degR G w - (nd G 8 + nd G 9) + 1 ≤ ∑ v ∈ V10 G, ar G w v := by
  have split : degR G w = ∑ v ∈ V10 G, ar G w v + ∑ v ∈ univ.filter (fun v => degR G v ≠ 10), ar G w v := by
    rw [degR, V10, sum_filter_add_sum_filter_not]
  have low : ∑ v ∈ univ.filter (fun v => degR G v ≠ 10), ar G w v ≤
      (#(univ.filter fun v => degR G v ≠ 10) : ℤ) - 1 := by
    have hmem : w ∈ univ.filter (fun v => degR G v ≠ 10) := by simp [hw]
    rw [← sum_erase_add _ _ hmem, ar_self, add_zero, ← Nat.cast_pred (card_pos.2 ⟨w, hmem⟩),
      ← card_erase_of_mem hmem, card_eq_sum_ones, Nat.cast_sum]
    exact sum_le_sum fun v _ => by simp only [ar]; split_ifs <;> norm_num
  have hL : (#(univ.filter fun v => degR G v ≠ 10) : ℤ) = nd G 8 + nd G 9 := by
    have : univ.filter (fun v => degR G v ≠ 10) =
        univ.filter (fun v => degR G v = 8) ∪ univ.filter (fun v => degR G v = 9) := by
      ext v; have := hdeg v; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
    rw [this, card_union_of_disjoint (disjoint_filter.2 fun v _ h8 h9 => by omega)]
    simp [nd]
  linarith

theorem rule1_global (hdeg : ∀ v, degR G v = 8 ∨ degR G v = 9 ∨ degR G v = 10) {u : Fin 22}
    (hu : IsExtremalRoot G u) :
    2 * nd G 8 * max 0 (9 - (nd G 8 + nd G 9)) + nd G 9 * max 0 (10 - (nd G 8 + nd G 9)) ≤ nd G 10 * omega G u := by
  set L := nd G 8 + nd G 9

  have upper : ∑ v ∈ V10 G, omega G v ≤ nd G 10 * omega G u := by
    have := sum_le_card_nsmul (V10 G) (omega G) (omega G u) fun v hv => hu.2 v (by simpa [V10] using hv)
    simpa [nd, V10, nsmul_eq_mul] using this

  have dc : ∑ v ∈ V10 G, omega G v = ∑ w, (10 - degR G w) * ∑ v ∈ V10 G, ar G w v := by
    simp only [omega, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
    rw [ar_symm G v w]; ring

  let g : Fin 22 → ℤ := fun w =>
    if degR G w = 8 then 2 * max 0 (9 - L) else if degR G w = 9 then max 0 (10 - L) else 0
  have term : ∀ w, g w ≤ (10 - degR G w) * ∑ v ∈ V10 G, ar G w v := by
    intro w
    have hnn : 0 ≤ ∑ v ∈ V10 G, ar G w v := sum_nonneg fun v _ => by simp only [ar]; split_ifs <;> norm_num
    rcases hdeg w with h | h | h
    · have := deg10_nbrs hdeg w (by omega)
      have hg : g w = 2 * max 0 (9 - L) := by simp [g, h]
      rw [hg, h]; rw [h] at this
      rcases le_total 0 (9 - L) with hl | hl
      · rw [max_eq_right hl]; linarith
      · rw [max_eq_left hl]; linarith
    · have := deg10_nbrs hdeg w (by omega)
      have hg : g w = max 0 (10 - L) := by simp [g, h]
      rw [hg, h]; rw [h] at this
      rcases le_total 0 (10 - L) with hl | hl
      · rw [max_eq_right hl]; linarith
      · rw [max_eq_left hl]; linarith
    · have hg : g w = 0 := by simp [g, h]
      rw [hg, h]; norm_num
  have lower : ∑ w, g w = 2 * nd G 8 * max 0 (9 - L) + nd G 9 * max 0 (10 - L) := by
    have : ∀ w, g w = (if degR G w = 8 then 1 else 0) * (2 * max 0 (9 - L))
        + (if degR G w = 9 then 1 else 0) * max 0 (10 - L) := by
      intro w; simp only [g]; split_ifs <;> simp_all
    simp only [this, sum_add_distrib, ← sum_mul, nd, card_filter]
    push_cast; ring
  rw [← lower]
  calc ∑ w, g w ≤ ∑ w, (10 - degR G w) * ∑ v ∈ V10 G, ar G w v := sum_le_sum fun w _ => term w
    _ = ∑ v ∈ V10 G, omega G v := dc.symm
    _ ≤ _ := upper

end LeapsInBounds.Proofs.BookRamsey4722
