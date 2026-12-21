module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsStar
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsS0
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.Glue

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

open LeapsInBounds.Proofs.BookRamsey4722.Ten Finset Tabs Chunk

theorem getL_eq_getD : ∀ (l : List Nat) (k : Nat), getL l k = l.getD k 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => getL_eq_getD l k

theorem packL_get {w : Nat} (_hw : 0 < w) :
    ∀ (l : List Nat) (i : Nat), (∀ j ≤ i, getL l j < 2 ^ w) → (packL w l >>> (w * i)) &&& (2 ^ w - 1) = getL l i := by
  intro l
  induction l with
  | nil => intro i _; simp [packL, getL]
  | cons a l ih =>
    intro i h
    have ha : a < 2 ^ w := h 0 (by omega)
    have hp : packL w (a :: l) = 2 ^ w * packL w l + a := by
      show a ||| (packL w l <<< w) = _
      rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.lor_comm, ← Nat.two_pow_add_eq_or_of_lt ha]
    rw [hp]
    cases i with
    | zero =>
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
        Nat.testBit_two_pow_mul_add _ ha]
      by_cases ht : t < w
      · simp [ht, getL]
      · have : a.testBit t = false := Nat.testBit_lt_two_pow
          (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : w ≤ t)))
        simp [ht, getL, this]
    | succ i =>
      have := ih i (fun j hj => h (j + 1) (by omega))
      rw [show getL (a :: l) (i + 1) = getL l i from rfl, ← this]
      congr 1
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_two_pow_mul_add _ ha]
      rw [ite_eq_right (by nlinarith)]
      congr 1; ring_nf; omega

def EncS (LO HI okm : ℕ) (c : ℕ → ℕ) (st : St) (s : State) : Prop :=
  EncB LO HI okm c st s ∧ ∀ i, i ∉ s.P → s.X i = ∅

theorem encS_key {LO HI okm : ℕ} {c : ℕ → ℕ} {st : St} {s : State} (h : EncS LO HI okm c st s) :
    stateOf (st.Pm, st.XP) = s := by
  obtain ⟨⟨-, -, hPm, hXP, -⟩, hemp⟩ := h
  have hP : ∀ i : Fin 10, st.Pm.testBit i = decide (i ∈ s.P) := by
    intro i; rw [hPm i, uOf_fin]; simp [i.isLt]
  obtain ⟨P, X⟩ := s
  simp only [stateOf, State.mk.injEq]
  constructor
  · ext i; simp [hP i]
  · funext i
    by_cases hi : i ∈ P
    · rw [ite_eq_left (by rw [hP i]; simpa using hi)]
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hXP]
      have e1 : (11 * i.val + w.val) / 11 = i.val := by have := w.isLt; omega
      have e2 : (11 * i.val + w.val) % 11 = w.val := by have := w.isLt; omega
      have e3 : 11 * i.val + w.val < 110 := by have := w.isLt; have := i.isLt; omega
      rw [e1, e2, show xOf ⟨P, X⟩ i.val = xOf ⟨P, X⟩ i from rfl, testBit_xOf, uOf_fin]
      simp [e3, hi]
    · rw [ite_eq_right (by rw [hP i]; simpa using hi)]
      exact (hemp i hi).symm

section bridge
variable {adj deg : List ℕ} {LO HI ok8 ok9 ok10 : ℕ} {auts : List (List ℕ)} {cap : ℕ} {sx sn : List (ℕ × ℕ)}

theorem mkDatX_eq : mkDatX adj deg LO HI ok8 ok9 ok10 auts cap sx sn =
    { mkDat adj deg LO HI ok8 ok9 ok10 auts cap with SX := sx, SN := sn } := rfl

theorem candsOf_SX (d : Dat) (Dp K brk r : ℕ) : candsOf { d with SX := sx, SN := sn } Dp K brk r =
    candsOf d Dp K brk r := by cases d; rfl

theorem childSt_SX (d : Dat) (st : St) (r x : ℕ) : childSt { d with SX := sx, SN := sn } st r x =
    childSt d st r x := by cases d; rfl

theorem autOk_SX (d : Dat) (IN Pm : ℕ) (sg : List ℕ) :
    ∀ ps, autOk { d with SX := sx, SN := sn } IN Pm sg ps = autOk d IN Pm sg ps := by
  intro ps; induction ps with
  | nil => rfl
  | cons p ps ih => obtain ⟨i, j⟩ := p; simp only [autOk, ih]

theorem symOk_SX (d : Dat) (IN Pm : ℕ) :
    ∀ gs, symOk { d with SX := sx, SN := sn } IN Pm gs = symOk d IN Pm gs := by
  intro gs; induction gs with
  | nil => rfl
  | cons g gs ih => simp only [symOk, ih, autOk_SX]

theorem rowCut_SX (d : Dat) (t colw : ℕ) :
    ∀ i qxs qcs acc, rowCut { d with SX := sx, SN := sn } t colw i qxs qcs acc = rowCut d t colw i qxs qcs acc := by
  intro i qxs
  induction qxs generalizing i with
  | nil => intro qcs acc; rfl
  | cons qx qxs ih =>
    intro qcs acc
    cases qcs with
    | nil => rfl
    | cons qc qcs => simp only [rowCut, ih]; rfl

theorem wLoop_SX (d : Dat) (C : ℕ) (qxs qcs : List Pl) :
    ∀ w Ps, wLoop { d with SX := sx, SN := sn } C qxs qcs w Ps = wLoop d C qxs qcs w Ps := by
  intro w Ps
  induction Ps generalizing w with
  | nil => rfl
  | cons P Ps ih => simp only [wLoop, ih, rowCut_SX]; rfl

theorem fullOK_SX (d : Dat) (st : St) : fullOK { d with SX := sx, SN := sn } st = fullOK d st := by
  unfold fullOK
  rw [wLoop_SX]; rfl

end bridge

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
