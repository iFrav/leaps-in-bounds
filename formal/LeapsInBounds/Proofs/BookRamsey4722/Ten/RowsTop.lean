module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Bits
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Interface
public import LeapsInBounds.Proofs.BookRamsey4722.No9BitsWit

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows

open LeapsInBounds.Proofs.BookRamsey4722.Ten Finset

set_option linter.concreteInstances false

def mskF {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ x ∈ S.map Fin.valEmbedding, 2 ^ x

def LowBitStmt : Prop := ∀ n : Nat, n < 2 ^ 2048 → n ≠ 0 →
  ∀ y, n.testBit y = true ↔ (y = lg (n ^^^ (n &&& (n - 1))) ∨ (n &&& (n - 1)).testBit y = true)

def fullOK (d : Dat) (st : St) : Bool :=
  wLoop d st.C ((rowsOf 10 st.XP).map fun x => cnt d x) ((rowsOf 10 st.XP).map fun x => cnt d (d.FULL ^^^ x)) 0 d.PS

def stateOf (k : ℕ × ℕ) : State :=
  ⟨univ.filter fun i : Fin 10 => k.1.testBit i,
   fun i => if k.1.testBit i then univ.filter fun w : Fin 11 => k.2.testBit (11 * i + w) else ∅⟩

def starOK (d : Dat) (st : St) : Bool := starP d (st.C, st.XP)

structure StepSpec (d : Dat) (I : Inst) (tab : Tab) (auts : List (Fin 10 → Fin 10)) where
  Enc : St → State → Prop
  enc_P : ∀ {st s}, Enc st s → ∀ r : Fin 10, bit st.Pm r = decide (r ∈ s.P)
  cands_none : ∀ {st s} {r : Fin 10}, Enc st s → r ∉ s.P → candsOf d st.Dp st.K st.brk r = none →
    NodeDead I tab s
  cands_drop : ∀ {st s} {r : Fin 10} {cs : ℕ}, Enc st s → r ∉ s.P → candsOf d st.Dp st.K st.brk r = some cs →
    ∀ x : Finset (Fin 11), (x.card : ℤ) = I.c r → TieOK s x → cs.testBit (mskF x) = false →
      NodeDead I tab (s.place r x)
  cands_lt : ∀ {st s} {r : Fin 10} {cs : ℕ}, Enc st s → candsOf d st.Dp st.K st.brk r = some cs → cs < 2 ^ 2048
  child_dead : ∀ {st s} {r : Fin 10}, Enc st s → r ∉ s.P → ∀ x : Finset (Fin 11),
    guardOK (childSt d st r (mskF x)) = false → NodeDead I tab (s.place r x)
  child_lex : ∀ {st s} {r : Fin 10}, Enc st s → r ∉ s.P → ∀ x : Finset (Fin 11),
    guardOK (childSt d st r (mskF x)) = true →
    symOk d (childSt d st r (mskF x)).IN (childSt d st r (mskF x)).Pm d.AUTS = false →
      ∃ σ ∈ auts, LexBelow (s.place r x) σ
  child_enc : ∀ {st s} {r : Fin 10}, Enc st s → r ∉ s.P → ∀ x : Finset (Fin 11),
    guardOK (childSt d st r (mskF x)) = true →
    symOk d (childSt d st r (mskF x)).IN (childSt d st r (mskF x)).Pm d.AUTS = true →
      Enc (childSt d st r (mskF x)) (s.place r x)
  full : ∀ {st s}, Enc st s → s.P = univ → fullOK d st = true → SClosed I s (D0 I tab s)
  star : ∀ {st s}, Enc st s → s.P = univ → starOK d st = true → SClosed I s (D0 I tab s)
  enc_key : ∀ {st s}, Enc st s → stateOf (st.Pm, st.XP) = s

theorem candLoop_mono (d : Dat) (r : ℕ) (st : St) (only : Option ℕ) (next : St → Res → Res) :
    ∀ k cand acc, (candLoop d r st only next k cand acc).ok = true → acc.ok = true := by
  intro k
  induction k with
  | zero => intro cand acc h; simp [candLoop] at h
  | succ k ih =>
    intro cand acc h
    rw [candLoop] at h
    by_cases h0 : Nat.beq cand 0 = true
    · rw [h0, Bool.cond_true] at h; exact h
    · rw [Bool.not_eq_true] at h0
      rw [h0, Bool.cond_false] at h
      cases hok : acc.ok
      · rw [hok] at h; simp at h
      · rfl

theorem candLoop_child (hlb : LowBitStmt) (d : Dat) (r : ℕ) (st : St) (next : St → Res → Res) :
    ∀ k cand acc, cand < 2 ^ 2048 → (candLoop d r st none next k cand acc).ok = true →
      ∀ y, cand.testBit y = true →
        guardOK (childSt d st r y) = false ∨
        symOk d (childSt d st r y).IN (childSt d st r y).Pm d.AUTS = false ∨
        ∃ a, (next (childSt d st r y) a).ok = true := by
  intro k
  induction k with
  | zero => intro cand acc _ h; simp [candLoop] at h
  | succ k ih =>
    intro cand acc hlt h y hy
    rw [candLoop] at h
    have hc0 : cand ≠ 0 := by rintro rfl; simp at hy
    have hb0 : Nat.beq cand 0 = false := by
      cases hh : Nat.beq cand 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hh) hc0
    simp only [hb0, Bool.cond_false, land_eq, xor_eq, Nat.sub_eq] at h
    by_cases hg : (!acc.ok || Nat.ble d.CAP acc.n) = true
    · rw [hg, Bool.cond_true] at h; simp at h
    · rw [Bool.not_eq_true] at hg
      simp only [hg, Bool.cond_false] at h
      have hrest : cand &&& (cand - 1) < 2 ^ 2048 := lt_of_le_of_lt Nat.and_le_left hlt
      rcases (hlb cand hlt hc0 y).1 hy with hyx | hyr
      ·
        have hm := candLoop_mono d r st none next k _ _ h
        rw [← hyx] at hm
        by_cases h1 : guardOK (childSt d st r y) = true
        · by_cases h2 : symOk d (childSt d st r y).IN (childSt d st r y).Pm d.AUTS = true
          · simp only [h1, h2, Bool.not_true, Bool.cond_false] at hm
            exact Or.inr (Or.inr ⟨_, hm⟩)
          · exact Or.inr (Or.inl (by simpa using h2))
        · exact Or.inl (by simpa using h1)
      · exact ih _ _ hrest h y hyr

theorem rowrec_mono (d : Dat) (path : List ℕ) :
    ∀ k st acc, (rowrec d path k st acc).ok = true → acc.ok = true := by
  intro k
  induction k with
  | zero =>
    intro st acc h
    rw [rowrec, fullX] at h
    by_cases hc : Nat.ble d.CAP acc.f = true
    · rw [hc, Bool.cond_true] at h; simp at h
    · rw [Bool.not_eq_true] at hc
      rw [hc, Bool.cond_false] at h
      simp only [Bool.and_eq_true] at h
      exact h.1
  | succ k ih =>
    intro st acc h
    rw [rowrec] at h
    by_cases hk : inSX st.Pm st.XP d.SN = true
    · rw [hk, Bool.cond_true] at h; exact h
    rw [Bool.not_eq_true] at hk
    rw [hk, Bool.cond_false] at h
    cases hh : d.hints
    · rw [hh, Bool.cond_false] at h
      split at h
      · exact h
      · exact candLoop_mono d _ st _ _ _ _ _ h
    · rw [hh, Bool.cond_true] at h
      split at h
      · simp at h
      · rename_i r hs _
        by_cases hg : (bit st.Pm r || !Nat.blt r 10) = true
        · rw [hg, Bool.cond_true] at h; simp at h
        · rw [Bool.not_eq_true] at hg
          rw [hg, Bool.cond_false] at h
          split at h
          · exact h
          · have := candLoop_mono d _ st _ _ _ _ _ h; exact this

theorem fullX_ok {d : Dat} {st : St} {acc : Res} (h : (fullX d st.C st.XP acc).ok = true) :
    fullOK d st = true ∨ inSX st.C st.XP d.SX = true ∨ starOK d st = true := by
  rw [fullX] at h
  by_cases hc : Nat.ble d.CAP acc.f = true
  · rw [hc, Bool.cond_true] at h; simp at h
  · rw [Bool.not_eq_true] at hc
    rw [hc, Bool.cond_false] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with (h1 | h1) | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (by unfold starOK starP; exact h1))

theorem inSX_mem : ∀ {C XP : ℕ} {l : List (ℕ × ℕ)}, inSX C XP l = true → (C, XP) ∈ l
  | _, _, [], h => by simp [inSX] at h
  | C, XP, p :: ps, h => by
    simp only [inSX, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · have e1 := Nat.eq_of_beq_eq_true h1; have e2 := Nat.eq_of_beq_eq_true h2
      rw [show p = (C, XP) from Prod.ext e1 e2]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (inSX_mem h)

theorem full_closed {d : Dat} {I : Inst} {tab : Tab} {auts : List (Fin 10 → Fin 10)} (S : StepSpec d I tab auts)
    (hSX : ∀ p ∈ d.SX, starP d p = true) {st : St} {s : State} (hE : S.Enc st s) (hP : s.P = univ) {acc : Res}
    (h : (fullX d st.C st.XP acc).ok = true) : SClosed I s (D0 I tab s) := by
  rcases fullX_ok h with h1 | h1 | h1
  · exact S.full hE hP h1
  · exact S.star hE hP (hSX _ (inSX_mem h1))
  · exact S.star hE hP h1

theorem rows_tree (hlb : LowBitStmt) {d : Dat} {I : Inst} {tab : Tab} {auts : List (Fin 10 → Fin 10)}
    (S : StepSpec d I tab auts) (hh : d.hints = true) (hSX : ∀ p ∈ d.SX, starP d p = true)
    (hSN : ∀ key ∈ d.SN, Closed I tab auts (stateOf key)) :
    ∀ k st s acc, S.Enc st s → s.P.card + k = 10 → (rowrec d [] k st acc).ok = true → Closed I tab auts s := by
  intro k
  induction k with
  | zero =>
    intro st s acc hE hk h
    have hP : s.P = univ := Finset.eq_univ_of_card _ (by simpa using hk)
    rw [rowrec] at h
    exact Closed.stars s hP (full_closed S hSX hE hP h)
  | succ k ih =>
    intro st s acc hE hk h
    rw [rowrec] at h
    by_cases hkn : inSX st.Pm st.XP d.SN = true
    · have := hSN _ (inSX_mem hkn); rwa [S.enc_key hE] at this
    rw [Bool.not_eq_true] at hkn
    rw [hkn, Bool.cond_false, hh, Bool.cond_true] at h
    split at h
    · simp at h
    · rename_i r hs _
      by_cases hg : (bit st.Pm r || !Nat.blt r 10) = true
      · rw [hg, Bool.cond_true] at h; simp at h
      · rw [Bool.not_eq_true] at hg
        rw [hg, Bool.cond_false] at h
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.blt_eq] at hg
        obtain ⟨hpm, hr10⟩ := hg
        set rf : Fin 10 := ⟨r, hr10⟩
        have hr : rf ∉ s.P := by
          have := S.enc_P hE rf
          simp only [rf] at this
          rw [hpm] at this
          simpa using this.symm
        split at h
        · rename_i hc
          exact Closed.dead s (S.cands_none hE hr hc)
        · rename_i cs hc
          simp only [List.drop_nil, List.head?_nil] at h
          refine Closed.branch s rf hr fun x hx ht => ?_
          cases hb : cs.testBit (mskF x)
          · exact Closed.dead _ (S.cands_drop hE hr hc x hx ht hb)
          · rcases candLoop_child hlb d r st (rowrec d [] k) 2048 cs _ (S.cands_lt (r := rf) hE hc) h (mskF x) hb with
              h1 | h2 | ⟨a, ha⟩
            · exact Closed.dead _ (S.child_dead hE hr x h1)
            · by_cases h1 : guardOK (childSt d st r (mskF x)) = true
              · obtain ⟨σ, hσ, hl⟩ := S.child_lex hE hr x h1 h2
                exact Closed.lex _ σ hσ hl
              · exact Closed.dead _ (S.child_dead hE hr x (by simpa using h1))
            · by_cases h1 : guardOK (childSt d st r (mskF x)) = true
              · by_cases h2 : symOk d (childSt d st r (mskF x)).IN (childSt d st r (mskF x)).Pm d.AUTS = true
                · refine ih _ _ a (S.child_enc hE hr x h1 h2) ?_ ha
                  simp only [State.place]
                  rw [Finset.card_insert_of_notMem hr]; omega
                · obtain ⟨σ, hσ, hl⟩ := S.child_lex hE hr x h1 (by simpa using h2)
                  exact Closed.lex _ σ hσ hl
              · exact Closed.dead _ (S.child_dead hE hr x (by simpa using h1))

theorem check_closed (hlb : LowBitStmt) {d : Dat} {I : Inst} {tab : Tab} {auts : List (Fin 10 → Fin 10)}
    (S : StepSpec d I tab auts) (hh : d.hints = true) (hSX : ∀ p ∈ d.SX, starP d p = true)
    (hSN : ∀ key ∈ d.SN, Closed I tab auts (stateOf key)) {st : St} (hE : S.Enc st s0) {hs : List ℕ} {n f : ℕ}
    (h : check d st hs n f = true) : Closed I tab auts s0 := by
  simp only [check, run, runP, Bool.and_eq_true] at h
  exact rows_tree hlb S hh hSX hSN 10 st s0 _ hE (by simp [s0]) h.1.1.1

theorem mskF_filter {y : ℕ} (hy : y < 2048) : mskF (univ.filter fun w : Fin 11 => y.testBit w) = y := by
  show No9.msk _ = y
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 11
  · have := No9.msk_bit (univ.filter fun w : Fin 11 => y.testBit w) ⟨t, ht⟩
    simp only [mem_filter, mem_univ, true_and] at this
    rw [this]; cases y.testBit t <;> rfl
  · rw [No9.msk_bit_ge _ (by omega : 11 ≤ t)]
    have e : (2 : ℕ) ^ 11 = 2048 := by norm_num
    have : y < 2 ^ t := lt_of_lt_of_le (e ▸ hy) (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.testBit_eq_false_of_lt this).symm

theorem walk_tree (hlb : LowBitStmt) {d : Dat} {I : Inst} {tab : Tab} {auts : List (Fin 10 → Fin 10)}
    (S : StepSpec d I tab auts) (hh : d.hints = true) (hSX : ∀ p ∈ d.SX, starP d p = true)
    (hSN : ∀ key ∈ d.SN, Closed I tab auts (stateOf key)) (key : ℕ × ℕ) :
    ∀ (p : List ℕ) k st s acc, S.Enc st s → s.P.card + k = 10 → (walkK d key p k st acc).ok = true →
      Closed I tab auts (stateOf key)
  | [], k, st, s, acc, hE, hk, h => by
    rw [walkK] at h
    by_cases hc : (Nat.beq st.Pm key.1 && Nat.beq st.XP key.2) = true
    · rw [hc, Bool.cond_true] at h
      simp only [Bool.and_eq_true] at hc
      have e : (st.Pm, st.XP) = key := Prod.ext (Nat.eq_of_beq_eq_true hc.1) (Nat.eq_of_beq_eq_true hc.2)
      rw [← e, S.enc_key hE]
      exact rows_tree hlb S hh hSX hSN k st s acc hE hk h
    · rw [Bool.not_eq_true] at hc
      rw [hc, Bool.cond_false] at h; simp at h
  | _ :: _, 0, _, _, _, _, _, h => by rw [walkK] at h; simp at h
  | y :: p, k + 1, st, s, acc, hE, hk, h => by
    rw [walkK] at h
    split at h
    · simp at h
    · rename_i r hs _
      by_cases hg : (bit st.Pm r || !Nat.blt r 10) = true
      · rw [hg, Bool.cond_true] at h; simp at h
      · rw [Bool.not_eq_true] at hg
        rw [hg, Bool.cond_false] at h
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.blt_eq] at hg
        obtain ⟨hpm, hr10⟩ := hg
        set rf : Fin 10 := ⟨r, hr10⟩
        have hr : rf ∉ s.P := by
          have := S.enc_P hE rf
          simp only [rf] at this
          rw [hpm] at this
          simpa using this.symm
        split at h
        · simp at h
        · rename_i cs hc
          by_cases hb : (!bit cs y || !Nat.blt y 2048 || !guardOK (childSt d st r y) ||
              !symOk d (childSt d st r y).IN (childSt d st r y).Pm d.AUTS) = true
          · rw [hb, Bool.cond_true] at h; simp at h
          · rw [Bool.not_eq_true] at hb
            rw [hb, Bool.cond_false] at h
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', Nat.blt_eq] at hb
            obtain ⟨⟨⟨-, hy⟩, h1⟩, h2⟩ := hb
            have hm := mskF_filter hy
            have hE' := S.child_enc hE hr (univ.filter fun w : Fin 11 => y.testBit w)
              (by simp only [rf]; rw [hm]; exact h1) (by simp only [rf]; rw [hm]; exact h2)
            simp only [rf] at hE'
            rw [hm] at hE'
            refine walk_tree hlb S hh hSX hSN key p k _ _ _ hE' ?_ h
            simp only [State.place]
            rw [Finset.card_insert_of_notMem hr]; omega

theorem checkK_closed (hlb : LowBitStmt) {d : Dat} {I : Inst} {tab : Tab} {auts : List (Fin 10 → Fin 10)}
    (S : StepSpec d I tab auts) (hh : d.hints = true) (hSX : ∀ p ∈ d.SX, starP d p = true)
    (hSN : ∀ key ∈ d.SN, Closed I tab auts (stateOf key)) {st : St} (hE : S.Enc st s0) {hs path : List ℕ}
    {key : ℕ × ℕ} {n f : ℕ} (h : checkK d st hs path key n f = true) : Closed I tab auts (stateOf key) := by
  simp only [checkK, Bool.and_eq_true] at h
  exact walk_tree hlb S hh hSX hSN key path 10 st s0 _ hE (by simp [s0]) h.1.1.1

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Rows
