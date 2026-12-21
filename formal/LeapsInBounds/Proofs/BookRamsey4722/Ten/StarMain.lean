module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.StarSound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Star

open Finset Rows

set_option exponentiation.threshold 5000

def SubB (a b : ℕ) : Prop := ∀ y, a.testBit y = true → b.testBit y = true

theorem lt_of_subB {a b : ℕ} (h : SubB a b) (hb : b < 2 ^ 2048) : a < 2 ^ 2048 :=
  Nat.lt_pow_two_of_testBit _ fun y hy => by
    cases ha : a.testBit y
    · rfl
    · have := h y ha; rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hy))] at this
      exact absurd this Bool.false_ne_true

theorem lt4096 {a : ℕ} (h : a < 2 ^ 2048) : a < 2 ^ 4096 := lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))

variable {d : Dat} (hd : DOK d) (I : Inst) (s : State) (cols : List ℕ)
  (hcols : ∀ u : Fin 11, getL cols u = No9.msk (s.col u)) (hclen : cols.length = 11)

def Good (Ds R : List ℕ) : Prop :=
  R.length = 11 ∧ (∀ w < 11, SubB (getL R w) (getL Ds w)) ∧
    ∀ w : Fin 11, ∀ Y ∈ domOf Ds w, Y ∉ domOf R w → Unsupp I s (domOf Ds) w Y

include hd hcols in
theorem sweepY_good (Ds : List ℕ) (hlt : ∀ w < 11, getL Ds w < 2 ^ 2048) : Good I s Ds (sweepY d Ds cols) := by
  have hg : ∀ w < 11, getL (sweepY d Ds cols) w = selL (supp d Ds cols w) 2048 (getL Ds w) 0 :=
    fun w hw => getL_map_range _ hw
  refine ⟨by simp [sweepY], fun w hw y hy => ?_, fun w Y hY hY' => ?_⟩
  · rw [hg w hw] at hy
    rcases selL_sub _ 2048 _ 0 y (lt4096 (hlt w hw)) hy with h | h
    · simp at h
    · exact h
  · rw [mem_domOf] at hY hY'
    rw [hg w w.isLt] at hY'
    have hs : supp d Ds cols w (No9.msk Y) = false := by
      cases hs : supp d Ds cols w (No9.msk Y)
      · rfl
      · exact absurd (selL_mem _ 2048 _ 0 _ (hlt w w.isLt) (lt4096 (hlt w w.isLt)) hY hs) (by simpa using hY')
    simp only [supp, List.all_eq_false, List.mem_range] at hs
    obtain ⟨v, hv, hf⟩ := hs
    obtain ⟨hvw, hZ⟩ := supV_false hd s cols hcols Ds w ⟨v, hv⟩ Y (by simpa using hf)
    exact unsupp_of I s _ w ⟨v, hv⟩ hvw Y fun Z hZ' => hZ Z (mem_domOf.1 hZ')

theorem parV_get (cols : List ℕ) (v w : ℕ) (hw : w < cols.length) :
    (parV d cols v).getD w (0, 0) =
      (popT d (Nat.land (getL cols w) (getL cols v)), Nat.add (popT d (getL cols w)) (popT d (getL cols v))) := by
  rw [parV, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hw, Option.map_some,
    Option.getD_some, getL_eq cols w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, Option.getD_some]

theorem parV_len (cols : List ℕ) (v : ℕ) : (parV d cols v).length = cols.length := by simp [parV]

variable (D0s : List ℕ) (hD0len : D0s.length = 11) (hD0lt : ∀ w < 11, getL D0s w < 2 ^ 2048)

include hd hcols hclen hD0len hD0lt in
theorem sweepV_good (Ds0 : List ℕ) (hsub : ∀ w < 11, SubB (getL Ds0 w) (getL D0s w)) (chg : ℕ) :
    ∀ (zss : List (List ZQ)) (v : ℕ) (R : List ℕ), zss = (D0s.drop v).map (zqs d 2048) → v + zss.length = 11 →
      Good I s Ds0 R → Good I s Ds0 (sweepV d Ds0 cols chg v zss R)
  | [], _, R, _, _, h => h
  | zs :: zss, v, R, hz, hv, hR => by
    have hv11 : v < 11 := by simp at hv; omega
    have hdrop : D0s.drop v = getL D0s v :: D0s.drop (v + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), getL_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hdrop, List.map_cons] at hz
    obtain ⟨rfl, hz'⟩ := List.cons.inj hz
    rw [sweepV]
    cases hb : bit chg v
    · exact sweepV_good Ds0 hsub chg zss (v + 1) R hz' (by simp at hv ⊢; omega) hR
    · simp only [Bool.not_true, Bool.cond_false]
      apply sweepV_good Ds0 hsub chg zss (v + 1) _ hz' (by simp at hv ⊢; omega)
      obtain ⟨hRl, hRs, hRu⟩ := hR
      set sv := supAll d (getL d.PS v) (getL Ds0 v) (parV d cols v) (zqs d 2048 (getL D0s v)) (List.replicate 11 0)
      have hsvl : sv.length = 11 := supAll_len d _ _ _ (by rw [parV_len, hclen]) _ _ (by simp)
      have hget : ∀ w < 11, getL (andL R (setL sv v d.U)) w = Nat.land (getL R w) (getL (setL sv v d.U) w) :=
        fun w hw => andL_get _ _ w (by omega) (by rw [setL_len]; exact hw)
      refine ⟨by rw [andL_len, hRl, setL_len]; rfl, fun w hw y hy => ?_, fun w Y hY hY' => ?_⟩
      · rw [hget w hw, land_eq, Nat.testBit_land, Bool.and_eq_true] at hy
        exact hRs w hw y hy.1
      · by_cases hYR : Y ∈ domOf R w
        · rw [mem_domOf, hget w w.isLt, land_eq, Nat.testBit_land, mem_domOf.1 hYR, Bool.true_and,
            setL_get _ _ _ w.isLt] at hY'
          have hwv : (w : ℕ) ≠ v := fun e => by
            rw [ite_eq_left e, U_bit hd (msk_lt11 Y)] at hY'; exact hY' rfl
          rw [ite_eq_right hwv] at hY'
          have hz0 := supAll_zero d (getL d.PS v) (getL Ds0 v) (parV d cols v) (by rw [parV_len, hclen]) w.isLt
            (zqs d 2048 (getL D0s v)) (List.replicate 11 0) (by simp) (Bool.eq_false_iff.2 hY')
          refine unsupp_of I s _ w ⟨v, hv11⟩ (fun e => hwv (by rw [← e])) Y fun Z hZ => ?_
          have hZv : (getL Ds0 v).testBit (No9.msk Z) = true := mem_domOf.1 hZ
          obtain ⟨Zq, hZq, hzz⟩ := zqs_mem d 2048 _ (hD0lt v hv11) (lt4096 (hD0lt v hv11)) _ (hsub v hv11 _ hZv)
          have hf := zqs_form d 2048 _ Zq hZq
          have h2 := hz0.2 Zq hZq (by rw [hzz]; exact hZv)
          rw [hf, hzz, parV_get _ v w (by rw [hclen]; exact w.isLt)] at h2
          exact tz_false hd s cols hcols w ⟨v, hv11⟩ Y Z h2
        · exact hRu w Y hY hYR

include hd hcols hclen hD0len hD0lt in
theorem sweep_good (Ds : List ℕ) (hlen : Ds.length = 11) (hsub : ∀ w < 11, SubB (getL Ds w) (getL D0s w))
    (chg : ℕ) : Good I s Ds (sweep d (D0s.map (zqs d 2048)) Ds cols chg) :=
  sweepV_good hd I s cols hcols hclen D0s hD0len hD0lt Ds hsub chg _ 0 Ds (by simp) (by simp [hD0len])
    ⟨hlen, fun _ _ _ h => h, fun _ _ hY hY' => absurd hY hY'⟩

theorem minW_lt (Ds : List ℕ) : minW d Ds < 11 := by
  unfold minW
  suffices ∀ (l : List ℕ) (b : ℕ × ℕ), b.2 < 11 → (∀ w ∈ l, w < 11) →
      (l.foldl (fun (b : ℕ × ℕ) w => cond (Nat.blt (pop2048 d (getL Ds w)) b.1) (pop2048 d (getL Ds w), w) b) b).2 < 11
    from this _ _ (by decide) fun w hw => List.mem_range.1 hw
  intro l
  induction l with
  | nil => intro b hb _; exact hb
  | cons a l ih =>
    intro b hb hl
    rw [List.foldl_cons]
    apply ih _ _ fun w hw => hl w (List.mem_cons_of_mem _ hw)
    cases Nat.blt (pop2048 d (getL Ds a)) b.1
    · exact hb
    · exact hl a List.mem_cons_self

theorem domOf_setL (Ds : List ℕ) (w : Fin 11) (Y : Finset (Fin 11)) :
    domOf (setL Ds w (Nat.shiftLeft 1 (No9.msk Y))) = Function.update (domOf Ds) w {Y} := by
  funext u; ext Z
  rw [mem_domOf, setL_get _ _ _ u.isLt, Function.update_apply]
  by_cases h : u = w
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, mem_singleton, No9B.sl, Nat.testBit_two_pow]
    constructor
    · intro e; exact (msk_inj (by simpa using e)).symm
    · intro e; subst e; simp
  · rw [ite_eq_right (fun e => h (Fin.ext e)), ite_eq_right h, mem_domOf]

include hd hcols hclen hD0len hD0lt in

theorem closeF_sound : ∀ (n : ℕ) (Ds : List ℕ) (chg : ℕ), Ds.length = 11 →
    (∀ w < 11, SubB (getL Ds w) (getL D0s w)) → closeF d (D0s.map (zqs d 2048)) cols n Ds chg = true →
      SClosed I s (domOf Ds)
  | 0, _, _, _, _, h => by simp [closeF] at h
  | n + 1, Ds, chg, hlen, hsub, h => by
    have hlt : ∀ w < 11, getL Ds w < 2 ^ 2048 := fun w hw => lt_of_subB (hsub w hw) (hD0lt w hw)
    rw [closeF] at h
    cases hE : (List.range 11).any (fun w => Nat.beq (getL Ds w) 0)
    · rw [hE, Bool.cond_false] at h
      generalize hDs' : cond (Nat.beq chg 2047) (sweepY d Ds cols) (sweep d (D0s.map (zqs d 2048)) Ds cols chg)
        = Ds' at h
      have hG : Good I s Ds Ds' := by
        rw [← hDs']
        cases Nat.beq chg 2047
        · exact sweep_good hd I s cols hcols hclen D0s hD0len hD0lt Ds hlen hsub chg
        · exact sweepY_good hd I s cols hcols Ds hlt
      obtain ⟨hGl, hGs, hGu⟩ := hG
      cases hc : Nat.beq (chgOf Ds Ds') 0
      · simp only [hc, Bool.not_false, Bool.cond_true] at h
        have hk := closeF_sound n Ds' (chgOf Ds Ds') hGl (fun w hw y hy => hsub w hw y (hGs w hw y hy)) h
        exact del_many I s (domOf Ds) (domOf Ds')
          (fun w Y hY => mem_domOf.2 (hGs w w.isLt _ (mem_domOf.1 hY))) hGu hk
      · simp only [hc, Bool.not_true, Bool.cond_false] at h
        have hw := minW_lt (d := d) Ds
        generalize minW d Ds = w at h hw
        refine SClosed.split (domOf Ds) ⟨w, hw⟩ fun Y hY => ?_
        have hY1 : (getL Ds w).testBit (No9.msk Y) = true := mem_domOf.1 hY
        have hm : closeF d (D0s.map (zqs d 2048)) cols n (setL Ds w (Nat.shiftLeft 1 (No9.msk Y)))
            (Nat.shiftLeft 1 w) = true :=
          allL_mem _ 2048 _ h (hlt w hw) (lt4096 (hlt w hw)) (No9.msk Y) hY1
        have hsub' : ∀ u < 11, SubB (getL (setL Ds w (Nat.shiftLeft 1 (No9.msk Y))) u) (getL D0s u) := by
          intro u hu y hy
          rw [setL_get _ _ _ hu] at hy
          split_ifs at hy with e
          · rw [No9B.sl, Nat.testBit_two_pow] at hy
            have : No9.msk Y = y := by simpa using hy
            subst e; rw [← this]; exact hsub _ hw _ hY1
          · exact hsub u hu y hy
        have hk := closeF_sound n (setL Ds w (Nat.shiftLeft 1 (No9.msk Y))) _ (setL_len _ _ _) hsub' hm
        rw [domOf_setL Ds ⟨w, hw⟩ Y] at hk
        exact hk
    · rw [hE, Bool.cond_true] at h
      simp only [List.any_eq_true, List.mem_range] at hE
      obtain ⟨w, hw, h0⟩ := hE
      refine SClosed.empty (domOf Ds) ⟨w, hw⟩ ?_
      ext Y; simp [mem_domOf, Nat.eq_of_beq_eq_true h0]

omit hcols hclen in
include hd in

theorem starX_sound (C : ℕ) (qxs qcs : List Pl)
    (hC : ∀ u : Fin 11, Nat.land (Nat.shiftRight C (Nat.mul 10 u)) 1023 = No9.msk (s.col u))
    (hlt : ∀ w < 11, d0of d C qxs qcs w < 2 ^ 2048) (h : starX d C qxs qcs = true) :
    SClosed I s (fun (w : Fin 11) => univ.filter fun (Y : Finset (Fin 11)) =>
      (d0of d C qxs qcs w).testBit (No9.msk Y) = true) := by
  have h' : closeF d (((List.range 11).map (d0of d C qxs qcs)).map (zqs d 2048))
      ((List.range 11).map fun w => Nat.land (Nat.shiftRight C (Nat.mul 10 w)) 1023) 400
      ((List.range 11).map (d0of d C qxs qcs)) 2047 = true := h
  have hk := closeF_sound hd I s _ (fun u => by rw [getL_map_range _ u.isLt]; exact hC u) (by simp)
    ((List.range 11).map (d0of d C qxs qcs)) (by simp) (fun w hw => by rw [getL_map_range _ hw]; exact hlt w hw)
    400 _ 2047 (by simp) (fun _ _ _ h => h) h'
  have e : domOf ((List.range 11).map (d0of d C qxs qcs)) =
      fun (w : Fin 11) => univ.filter fun (Y : Finset (Fin 11)) => (d0of d C qxs qcs w).testBit (No9.msk Y) = true := by
    funext w; ext Y; rw [mem_domOf, getL_map_range _ w.isLt]; simp
  rw [e] at hk; exact hk

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Star
