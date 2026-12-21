module

public import LeapsInBounds.Proofs.BookRamsey4722.LocalH

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Gen

open Finset

variable {dP hP cP : ℕ}

def PathProp (Iso : LocalH dP hP cP → LocalH dP hP cP → Prop) : Prop :=
  ∀ (leafOk : ℕ → ℕ → Bool) (t i A R s : ℕ) (L : LocalH dP hP cP), i + t ≤ 10 →
    genRows leafOk dP hP cP t i A R s % 2 = 1 → Encodes L.H i A → EncodesR L.H hP i R →
    ∃ L', Iso L L' ∧ ∃ A' R', Encodes L'.H (i + t) A' ∧ EncodesR L'.H hP (i + t) R' ∧ leafOk A' R' = true

def memN (k : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => Nat.beq k x || memN k xs

theorem memN_iff (k : ℕ) (l : List ℕ) : memN k l = true ↔ k ∈ l := by
  induction l with
  | nil => simp [memN]
  | cons x xs ih => simp [memN, ih]

def stKey (A R : ℕ) : ℕ := A * 2 ^ 40 + R

def frontOk (F : List ℕ) (A R : ℕ) : Bool := Nat.blt R (2 ^ 40) && memN (stKey A R) F

theorem frontOk_spec {F : List ℕ} {A R : ℕ} (h : frontOk F A R = true) :
    stKey A R ∈ F ∧ stKey A R / 2 ^ 40 = A ∧ stKey A R % 2 ^ 40 = R := by
  simp only [frontOk, Bool.and_eq_true, Nat.blt_eq, memN_iff] at h
  refine ⟨h.2, ?_, ?_⟩
  · rw [stKey, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h.1, zero_add]
  · rw [stKey, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h.1]

theorem encodes_zero (H : Fin 10 → Fin 10 → Prop) : Encodes H 0 0 := by
  intro v j; simp

theorem encodesR_zero (H : Fin 10 → Fin 10 → Prop) [DecidableRel H] : EncodesR H hP 0 hP := by
  intro v _; simp

theorem leaf_cover (Iso : LocalH dP hP cP → LocalH dP hP cP → Prop)
    (htrans : ∀ a b c, Iso a b → Iso b c → Iso a c) (hpath : PathProp Iso)
    (D : ℕ) (hD : D ≤ 10) (F Lp : List ℕ) (s0 : ℕ)
    (htop : genRows (frontOk F) dP hP cP D 0 0 hP s0 % 2 = 1)
    (hchunk : ∀ k ∈ F, ∃ s, genRows (fun A _ => memN A Lp) dP hP cP (10 - D) D (k / 2 ^ 40) (k % 2 ^ 40) s % 2 = 1)
    (L : LocalH dP hP cP) : ∃ L', Iso L L' ∧ ∃ A, Encodes L'.H 10 A ∧ A ∈ Lp := by
  obtain ⟨L1, h1, A1, R1, hA1, hR1, hF⟩ :=
    hpath _ D 0 0 hP s0 L (by omega) htop (encodes_zero L.H) (encodesR_zero L.H)
  obtain ⟨hmem, e1, e2⟩ := frontOk_spec hF
  obtain ⟨s, hs⟩ := hchunk _ hmem
  rw [e1, e2] at hs
  simp only [zero_add] at hA1 hR1
  obtain ⟨L2, h2, A2, R2, hA2, -, hL⟩ := hpath _ (10 - D) D A1 R1 s L1 (by omega) hs hA1 hR1
  refine ⟨L2, htrans _ _ _ h1 h2, A2, ?_, (memN_iff _ _).1 hL⟩
  rwa [show D + (10 - D) = 10 by omega] at hA2

end LeapsInBounds.Proofs.BookRamsey4722.Gen
