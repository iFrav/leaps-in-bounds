module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelData
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverReps
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverCutList

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs

open Finset

def mkA (P : ℕ) : List ℕ := (List.range 10).map fun i => P / 2 ^ (10 * i) % 2 ^ 10

def Qc (k : ℕ) : Bool :=
  repCov (G10.tagOf.getD k 0) (mkA (G10.RL.getD k 0)) (G10.cutsRL.getD k []) (survD.getD k []) (autsD.getD k [])
def Qs (k : ℕ) : Bool := repSurv (G10.tagOf.getD k 0) (survD.getD k []) (autsD.getD k [])

theorem Q_sound {k : ℕ} (h : (Qc k && Qs k) = true) :
    LabelCoverOK Ten.L (fun i => G10.RL.getD k 0 / 2 ^ (10 * (i : ℕ)) % 2 ^ 10) := by
  rw [Bool.and_eq_true] at h
  have := labelCover_of2 h.1 h.2
  have he : (fun i : Fin 10 => am (mkA (G10.RL.getD k 0)) i) =
      fun i : Fin 10 => G10.RL.getD k 0 / 2 ^ (10 * (i : ℕ)) % 2 ^ 10 := by
    funext i; simp [am, mkA, i.isLt]
  rwa [he] at this

theorem all_split {Q : ℕ → Bool} (a n m b c : ℕ) (hb : a + n = b) (hc : n + m = c)
    (h1 : (List.range' a n).all Q = true) (h2 : (List.range' b m).all Q = true) : (List.range' a c).all Q = true := by
  subst hb hc
  rw [← List.range'_append, List.all_append, h1]
  simpa using h2

theorem labels_of_all (h : (List.range' 0 1430).all (fun k => Qc k && Qs k) = true) :
    ∀ k < 1430, LabelCoverOK Ten.L (fun i => G10.RL.getD k 0 / 2 ^ (10 * (i : ℕ)) % 2 ^ 10) := by
  intro k hk
  exact Q_sound (List.all_eq_true.1 h k (List.mem_range'.2 ⟨k, hk, by omega⟩))

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
