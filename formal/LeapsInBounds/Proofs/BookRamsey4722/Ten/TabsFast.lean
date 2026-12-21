module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.TabsBase

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

open Rows Finset

theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nland (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem nlor (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem nxor (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem nshl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem nshr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl

theorem fold_bit (l : List ℕ) (c : ℕ → Bool) (g : ℕ → ℕ) (acc x : ℕ) :
    (l.foldl (fun a v => bif c v then a ||| g v else a) acc).testBit x = true ↔
      acc.testBit x = true ∨ ∃ v ∈ l, c v = true ∧ (g v).testBit x = true := by
  induction l generalizing acc with
  | nil => simp
  | cons v l ih =>
    rw [List.foldl_cons, ih]
    cases hc : c v
    · simp [hc]
    · simp only [Bool.cond_true, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨u, hu, h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨v, Or.inl rfl, hc, h⟩
        · exact Or.inr ⟨u, Or.inr hu, h⟩
      · rintro (h | ⟨u, rfl | hu, h⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h.2)
        · exact Or.inr ⟨u, hu, h⟩

theorem plane_testBit (w : ℕ → ℕ) (q t : ℕ) :
    (plane w q).testBit t = (decide (t < 10) && (w t).testBit q) := by
  apply Bool.eq_iff_iff.2
  rw [plane]
  simp only [nlor, nshl]
  rw [fold_bit]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_range, Nat.one_shiftLeft,
    Nat.testBit_two_pow, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨v, hv, hc, rfl⟩; exact ⟨hv, hc⟩
  · rintro ⟨ht, hc⟩; exact ⟨t, ht, hc, rfl⟩

theorem plane_lt (w : ℕ → ℕ) (q : ℕ) : plane w q < 1024 := by
  have := Nat.lt_pow_two_of_testBit (plane w q) (n := 10) fun t ht => by
    rw [plane_testBit]; simp; omega
  simpa using this

theorem sum10_fin (f : ℕ → ℕ) : sum10 f = ∑ i : Fin 10, f i := by
  rw [Fin.sum_univ_eq_sum_range f]
  simp only [sum10, Finset.sum_range_succ, Finset.sum_range_zero, List.range_succ, List.range_zero,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.nil_append]
  ring

theorem pc_plane (w : ℕ → ℕ) (q J : ℕ) :
    pc (plane w q &&& J) = ∑ t : Fin 10, ((w t).testBit q && J.testBit t).toNat := by
  rw [pc_eq (lt_of_le_of_lt Nat.and_le_left (plane_lt w q)), cnt10]
  have : ((List.range 10).map fun t => ((plane w q &&& J).testBit t).toNat) =
      (List.range 10).map fun t => ((w t).testBit q && J.testBit t).toNat := by
    apply List.map_congr_left
    intro t ht
    rw [Nat.testBit_and, plane_testBit, decide_eq_true (List.mem_range.1 ht), Bool.true_and]
  rw [this]
  exact sum10_fin _

theorem dec16 : ∀ v < 16, v = (v.testBit 0).toNat + 2 * (v.testBit 1).toNat + 4 * (v.testBit 2).toNat +
    8 * (v.testBit 3).toNat := by decide

theorem wsum_eq (w : ℕ → ℕ) (hw : ∀ b < 10, w b < 16) (J : ℕ) :
    wsum4 w J = sum10 fun b => bif bit J b then w b else 0 := by
  rw [wsum4]
  simp only [nadd, nmul, nland]
  rw [pc_plane, pc_plane, pc_plane, pc_plane, sum10_fin, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [bit_eq]
  cases hJ : J.testBit t
  · simp
  · simp only [Bool.and_true, Bool.cond_true]
    exact (dec16 _ (hw t t.isLt)).symm

theorem okW_parts {rows : List Rw} (h : okW rows = true) :
    (∀ a < 10, (rowAt rows a).c < 16) ∧ ∀ a < 10, ∀ b < 10, Bp rows a b < 16 := by
  simp only [okW, all10, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq] at h
  exact ⟨fun a ha => (h a ha).1, fun a ha b hb => (h a ha).2 b hb⟩

theorem sum10_congr {f g : ℕ → ℕ} (h : ∀ a < 10, f a = g a) : sum10 f = sum10 g := by
  unfold sum10; congr 1; exact List.map_congr_left fun a ha => h a (List.mem_range.1 ha)

theorem CJ_spec (rows : List Rw) (J : ℕ) : CJ rows J = CJs rows J := by
  unfold CJ
  cases h : okW rows
  · rfl
  · rw [Bool.cond_true, wsum_eq _ (okW_parts h).1 J]; rfl

theorem SOJ_spec (rows : List Rw) (J : ℕ) : SOJ rows J = SOJs rows J := by
  unfold SOJ SOJs
  cases h : okW rows
  · rfl
  · rw [Bool.cond_true]
    apply sum10_congr
    intro a ha
    cases hJ : bit J a
    · rfl
    · simp only [Bool.cond_true]
      rw [wsum_eq _ (fun b hb => ?_) J]
      · apply sum10_congr
        intro b _
        unfold bpw
        cases bit J b <;> cases Nat.beq a b <;> rfl
      · unfold bpw
        cases Nat.beq a b
        · exact (okW_parts h).2 a ha b hb
        · simp

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
