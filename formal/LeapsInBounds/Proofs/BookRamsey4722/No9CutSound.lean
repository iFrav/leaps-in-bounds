module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Cut
public import LeapsInBounds.Proofs.BookRamsey4722.No9KBSound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9

open No9B

theorem eqL_sound : ∀ a b : List ℕ, eqL a b = true → a = b
  | [], [], _ => rfl
  | x :: as, y :: bs, h => by
    simp only [eqL, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_sound as bs h.2]
  | [], _ :: _, h => by simp [eqL] at h
  | _ :: _, [], h => by simp [eqL] at h

theorem eqLL_sound : ∀ a b : List (List ℕ), eqLL a b = true → a = b
  | [], [], _ => rfl
  | x :: as, y :: bs, h => by
    simp only [eqLL, Bool.and_eq_true] at h
    rw [eqL_sound x y h.1, eqLL_sound as bs h.2]
  | [], _ :: _, h => by simp [eqLL] at h
  | _ :: _, [], h => by simp [eqLL] at h

theorem eqK3_sound : ∀ a b : List (List (List ℕ)), eqK3 a b = true → a = b
  | [], [], _ => rfl
  | x :: as, y :: bs, h => by
    simp only [eqK3, Bool.and_eq_true] at h
    rw [eqLL_sound x y h.1, eqK3_sound as bs h.2]
  | [], _ :: _, h => by simp [eqK3] at h
  | _ :: _, [], h => by simp [eqK3] at h

theorem memL_sound (Xs : List ℕ) : ∀ dn : List (List ℕ), memL Xs dn = true → Xs ∈ dn
  | [], h => by simp [memL] at h
  | y :: ys, h => by
    simp only [memL, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [eqL_sound _ _ h]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (memL_sound Xs ys h)

theorem anyL_mono (f g : ℕ → Bool) (hfg : ∀ y, f y = true → g y = true) :
    ∀ n C, anyL f n C = true → anyL g n C = true
  | 0, _, h => by simp [anyL] at h
  | n + 1, C, h => by
    simp only [anyL] at h ⊢
    cases hC : Nat.beq C 0
    · simp only [hC, Bool.cond_false, Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact Or.inl (hfg _ h)
      · exact Or.inr (anyL_mono f g hfg n _ h)
    · simp [hC] at h

theorem bks_mem (dn : List (List ℕ)) (Xs : List ℕ) (k : ℕ) (h : Xs ∈ (bks dn).getD k []) : Xs ∈ dn := by
  rw [List.getD_eq_getElem?_getD] at h
  by_cases hk : k < 64
  · simp only [bks, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some] at h
    exact (List.mem_filter.1 h).1
  · simp [bks, hk] at h

section Cut

variable (cs : List ℕ) (Kt : List (List ℕ)) (ams : List ℕ) (d : ℕ) (dn : List (List ℕ))
  (hdn : ∀ Xs ∈ dn, nodeD cs Kt ams d Xs = true)

include hdn in
theorem rs_le : ∀ t i Xs, i + t = 9 → rs mkCst cs Kt ams t i Xs (qsOf Xs) (cntOf Xs) = true →
    rsH mkCst cs Kt ams d (bks dn) t i Xs (qsOf Xs) (cntOf Xs) = true
  | 0, i, Xs, _, h => by rw [rs] at h; rw [rsH]; exact h
  | t + 1, i, Xs, hi, h => by
    rw [rsH]
    cases hb : Nat.beq i d
    · rw [Bool.cond_false]
      rw [rs] at h
      refine anyL_mono _ _ (fun m hm => ?_) 4096 _ h
      have e1 : qsOf Xs ++ [cntL mkCst.Ps m ⟨0, 0, 0, 0⟩] = qsOf (Xs ++ [m]) := by
        rw [qsOf, qsOf, List.map_append]; rfl
      have e2 : stepC (cntOf Xs) m = cntOf (Xs ++ [m]) := by rw [cntOf, cntOf, List.foldl_append]; rfl
      have hm' : rs mkCst cs Kt ams t (i + 1) (Xs ++ [m]) (qsOf (Xs ++ [m])) (cntOf (Xs ++ [m])) = true := by
        rw [← e1, ← e2]; exact hm
      rw [e1, e2]
      exact rs_le t (i + 1) (Xs ++ [m]) (by omega) hm'
    · rw [Bool.cond_true]
      have hid : i = d := Nat.eq_of_beq_eq_true hb
      cases hm : memL Xs ((bks dn).getD (keyX Xs) [])
      · rfl
      · exfalso
        have := hdn Xs (bks_mem dn Xs _ (memL_sound Xs _ hm))
        have e : Nat.sub 9 d = t + 1 := by show 9 - d = t + 1; omega
        rw [nodeD, e, ← hid, h] at this
        simp at this

end Cut

theorem deadH_sound (qL L : List ℕ) (D : List Ent) (h : deadH qL L D = true)
    (hn : ∀ e ∈ D, ∀ Xs ∈ e.dn, nodeD (csB qL) e.Kt (amsB L) e.d Xs = true) : deadB qL L = true := by
  simp only [deadH, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hk, hD⟩ := h
  rw [deadB, eqK3_sound _ _ hk, List.all_eq_true]
  intro Kt hKt
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hKt
  have h1 := hD e he
  cases hr : rs mkCst (csB qL) e.Kt (amsB L) 9 0 [] [] (List.replicate 12 0)
  · rfl
  · have := rs_le (csB qL) e.Kt (amsB L) e.d e.dn (hn e he) 9 0 [] rfl hr
    simp only [qsOf, cntOf, List.map_nil, List.foldl_nil] at this
    rw [this] at h1
    simp at h1

end LeapsInBounds.Proofs.BookRamsey4722.No9
