module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelChk
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverKern
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverL

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

open Rows Finset LeapsInBounds.Proofs.BookRamsey4722.Ten LeapsInBounds.Proofs.BookRamseyGen

set_option linter.concreteInstances false

def keysOf (tag : ℕ) : List ℕ := LKeys.filter fun x => x / 65536 == tag

def repChk (tag : ℕ) (A : List ℕ) (cuts surv : List (ℕ × ℕ)) (auts : List (List ℕ)) (K : List ℕ) : Bool :=
  (K == keysOf tag) && (K.isEmpty || masksOf tag == A) && labelChk A cuts surv auts K

def survOf (S n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun t => (S / 2 ^ (24 * t) % 2 ^ 24 / 128, S / 2 ^ (24 * t) % 128)

def survOfL (cs : List (ℕ × ℕ)) : List (ℕ × ℕ) := cs.flatMap fun c => survOf c.1 c.2

theorem rowsOf_a (a e : List ℕ) {i : ℕ} (hi : i < 10) : (rowAt (Ten.rowsOf a e) i).a = a.getD i 0 := by
  simp [rowAt, Ten.rowsOf, hi]

theorem labsOf_getD (key : ℕ) {i : ℕ} (hi : i < 10) : (labsOf key).getD i 0 = key / 3 ^ i % 3 := by
  simp [labsOf, hi]

theorem labelCover_of {tag : ℕ} {A : List ℕ} {cuts surv : List (ℕ × ℕ)} {auts : List (List ℕ)} {K : List ℕ}
    (h : repChk tag A cuts surv auts K = true) : LabelCoverOK Ten.L (fun i => am A i) := by
  simp only [repChk, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨⟨hK, hm⟩, h⟩ := h
  intro e hw ⟨cfg, hr⟩
  have he : ∀ i, e i ≤ 2 := hw.2.2.1
  obtain ⟨τ, hbij, hpres, x, hmem, hx2⟩ := labelChk_sound h he
    (fun J k _ => sJ_nonneg hw hr (setOf J) k) (c66 hw hr)
  rw [hK] at hmem
  have hx1 : x / 65536 = tag := by
    have := (List.mem_filter.1 hmem).2; simpa using this
  have hmA : masksOf tag = A := by
    rcases hm with hm | hm
    · rw [hK] at hm; rw [hm] at hmem; simp at hmem
    · exact hm
  refine ⟨Equiv.ofBijective τ hbij, instOfKey x, List.mem_map.2 ⟨x, (List.mem_filter.1 hmem).1, rfl⟩,
    fun i j => ?_, fun i => ?_⟩
  · simp only [instOfKey, instOf, hx1, hmA, rowsOf_a _ _ i.isLt, Equiv.ofBijective_apply]
    rw [hpres i j]; rfl
  · simp only [instOfKey, instOf, hx2, labsOf_getD _ i.isLt, Equiv.ofBijective_apply]
    exact keyOf_digit (fun i => he (τ i)) i

def repCov (tag : ℕ) (A : List ℕ) (cuts cs : List (ℕ × ℕ)) (auts : List (List ℕ)) : Bool :=
  ((keysOf tag).isEmpty || masksOf tag == A) && (baseOK A cuts auts && covOK A cuts (survOfL cs))

def repSurv (tag : ℕ) (cs : List (ℕ × ℕ)) (auts : List (List ℕ)) : Bool := survOK (survOfL cs) auts (keysOf tag)

theorem repSurv_append (tag : ℕ) (a b : List (ℕ × ℕ)) (auts : List (List ℕ)) :
    repSurv tag (a ++ b) auts = (repSurv tag a auts && repSurv tag b auts) := by
  simp only [repSurv, survOK, survOfL, List.flatMap_append, List.all_append]

theorem labelCover_of2 {tag : ℕ} {A : List ℕ} {cuts cs : List (ℕ × ℕ)} {auts : List (List ℕ)}
    (h1 : repCov tag A cuts cs auts = true) (h2 : repSurv tag cs auts = true) :
    LabelCoverOK Ten.L (fun i => am A i) := by
  refine labelCover_of (tag := tag) (cuts := cuts) (auts := auts) (K := keysOf tag) (surv := survOfL cs) ?_
  simp only [repCov, repSurv, Bool.and_eq_true] at h1 h2
  simp only [repChk, labelChk, Bool.and_eq_true, h1, h2, beq_self_eq_true, and_self]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
