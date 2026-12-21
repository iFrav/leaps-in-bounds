module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Task
public import LeapsInBounds.Proofs.BookRamsey4722.No9CutSound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9

open No9B

theorem upto_get (P : ℕ → Prop) : ∀ n a, upto P a n → ∀ j, a ≤ j → j < a + n → P j
  | 0, _, _, j, h1, h2 => absurd h2 (by omega)
  | n + 1, a, h, j, h1, h2 => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact upto_get P n (a + 1) h.2 j (by omega) (by omega)

theorem slT_cover (r k : ℕ) : ∀ (ss : List ℕ) (a x : ℕ), a ≤ x → x < a + sumN ss →
    ∃ a' s, (r, k, a', s) ∈ slT r k ss a ∧ a' ≤ x ∧ x < a' + s
  | [], a, x, _, h => by simp [sumN] at h; omega
  | s :: ss, a, x, h1, h2 => by
    by_cases hx : x < a + s
    · exact ⟨a, s, List.mem_cons_self, h1, hx⟩
    · have e : sumN (s :: ss) = s + sumN ss := rfl
      obtain ⟨a', s', hm, h3, h4⟩ := slT_cover r k ss (a + s) x (by omega) (by omega)
      exact ⟨a', s', List.mem_cons_of_mem _ hm, h3, h4⟩

theorem entT_sub (r : ℕ) : ∀ (es : List (Ent × List ℕ)) (k0 j : ℕ) (hj : j < es.length),
    ∀ t ∈ (r, k0 + j + 1, 0, 0) :: slT r (k0 + j + 1) es[j].2 0, t ∈ entT r k0 es
  | [], _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | e :: es, k0, 0, _, t, ht => List.mem_append_left _ ht
  | e :: es, k0, j + 1, hj, t, ht => by
    apply List.mem_append_right
    have := entT_sub r es (k0 + 1) j (by simp at hj; omega) t (by
      rw [show k0 + 1 + j + 1 = k0 + (j + 1) + 1 by omega]; exact ht)
    exact this

theorem recT_sub : ∀ (Rs : List Rec) (r0 i : ℕ) (hi : i < Rs.length),
    ∀ t ∈ (r0 + i, 0, 0, 0) :: entT (r0 + i) 0 Rs[i].es, t ∈ recT r0 Rs
  | [], _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | R :: Rs, r0, 0, _, t, ht => List.mem_append_left _ ht
  | R :: Rs, r0, i + 1, hi, t, ht => by
    apply List.mem_append_right
    exact recT_sub Rs (r0 + 1) i (by simp at hi; omega) t (by
      rw [show r0 + 1 + i = r0 + (i + 1) by omega]; exact ht)

theorem getD_get {α : Type} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

theorem sumN_eq : ∀ l : List ℕ, sumN l = l.sum
  | [] => rfl
  | a :: as => by rw [sumN, List.sum_cons, ← sumN_eq as]; rfl

theorem tasks_dead (q : List ℕ) (recs : List Rec) (h : ∀ t ∈ recT 0 recs, runT q recs t = true) :
    ∀ R ∈ recs, deadB q R.L = true := by
  intro R hR
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hR
  have hsub := recT_sub recs 0 i hi
  rw [Nat.zero_add] at hsub
  have hg : recs.getD i ⟨[], []⟩ = recs[i] := getD_get _ _ _ hi
  have h0 := h _ (hsub _ List.mem_cons_self)
  simp only [runT, hg, Nat.beq_refl, Bool.cond_true, Bool.and_eq_true, List.all_eq_true] at h0
  obtain ⟨hk, hsz⟩ := h0
  have hE : ∀ k (hk : k < recs[i].es.length), ∀ t ∈ (i, k + 1, 0, 0) :: slT i (k + 1) recs[i].es[k].2 0,
      runT q recs t = true := fun k hk t ht => h t (hsub t (List.mem_cons_of_mem _ (entT_sub i _ 0 k hk t
        (by rw [Nat.zero_add]; exact ht))))
  have hgE : ∀ k (hk : k < recs[i].es.length), (recs[i].es.getD (Nat.sub (k + 1) 1) (⟨[], 0, []⟩, [])) =
      recs[i].es[k] := fun k hk => by
    rw [show Nat.sub (k + 1) 1 = k from rfl, getD_get _ _ _ hk]
  refine deadH_sound q recs[i].L (recs[i].es.map fun e => e.1) ?_ ?_
  · simp only [deadH, List.map_map, Bool.and_eq_true, List.all_eq_true]
    refine ⟨hk, fun e he => ?_⟩
    obtain ⟨k, hkl, rfl⟩ := List.getElem_of_mem he
    rw [List.length_map] at hkl
    have := hE k hkl _ List.mem_cons_self
    simp only [runT, hg, show Nat.beq (k + 1) 0 = false from rfl, Bool.cond_false, hgE k hkl, Nat.beq_refl,
      Bool.cond_true] at this
    simpa using this
  · intro e he Xs hX
    obtain ⟨k, hkl, rfl⟩ := List.getElem_of_mem he
    rw [List.length_map] at hkl
    simp only [List.getElem_map] at hX ⊢
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hX
    have hs := hsz _ (List.getElem_mem hkl)
    have hlen : (recs[i].es[k]).1.dn.length = sumN (recs[i].es[k]).2 := (Nat.eq_of_beq_eq_true hs).symm
    obtain ⟨a, s, hm, h1, h2⟩ := slT_cover i (k + 1) _ 0 x (Nat.zero_le _) (by rw [Nat.zero_add, ← hlen]; exact hx)
    have := hE k hkl _ (List.mem_cons_of_mem _ hm)
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    simp only [runT, hg, show Nat.beq (k + 1) 0 = false from rfl, Bool.cond_false, hgE k hkl,
      show Nat.beq (s' + 1) 0 = false from rfl, List.all_eq_true] at this
    apply this
    have hlt : x - a < ((recs[i].es[k].1.dn.drop a).take (s' + 1)).length := by
      simp only [List.length_take, List.length_drop]; omega
    have e2 : ((recs[i].es[k].1.dn.drop a).take (s' + 1))[x - a] = recs[i].es[k].1.dn[x] := by
      simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
    rw [← e2]; exact List.getElem_mem hlt

theorem upto_dead (q : List ℕ) (recs : List Rec) (n : ℕ) (hn : (recT 0 recs).length = n)
    (hu : upto (fun j => ckT q recs j = true) 0 n) : ∀ R ∈ recs, deadB q R.L = true := by
  refine tasks_dead q recs fun t ht => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  have := upto_get _ n 0 hu j (Nat.zero_le _) (by omega)
  rw [ckT, getD_get _ _ _ hj] at this
  exact this

end LeapsInBounds.Proofs.BookRamsey4722.No9
