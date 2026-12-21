module

public import LeapsInBounds.Proofs.BookRamsey4722.LexRoot

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.Proofs.BookRamsey4722.TGlue Finset

set_option linter.concreteInstances false

def setOf {n : ℕ} (x : ℕ) : Finset (Fin n) := univ.filter fun w => x.testBit w.val

structure Inst where
  adj : Fin 10 → ℕ
  e : Fin 10 → ℕ
  fact : ℕ
  pet : Bool

namespace Inst
variable (I : Inst)
def H (i : Fin 10) : Finset (Fin 10) := setOf (I.adj i)
def d (i : Fin 10) : ℕ := 10 - I.e i
def h (i : Fin 10) : ℕ := (I.H i).card

def c (i : Fin 10) : ℤ := (I.d i : ℤ) - 1 - I.h i

def E : ℤ := ∑ i, (I.e i : ℤ)

def L (i j : Fin 10) : ℤ := if j ∈ I.H i then 3 else (I.d i : ℤ) + I.d j - 14

def B (i j : Fin 10) : ℤ := I.L i j - 1 - (I.H i ∩ I.H j).card
end Inst

def WF (I : Inst) : Prop :=
  (∀ i, i ∉ I.H i) ∧ (∀ i j, j ∈ I.H i ↔ i ∈ I.H j) ∧ (∀ i, I.e i ≤ 2) ∧ (∀ i, 0 ≤ I.c i ∧ I.c i ≤ 11) ∧
  I.fact ≤ 3 ∧ (I.pet = true ↔ I.fact = 3) ∧
  (I.pet = true → (∀ i, I.h i = 3) ∧ (∀ i j, j ∈ I.H i → I.H i ∩ I.H j = ∅) ∧
    (∀ i j, i ≠ j → j ∉ I.H i → (I.H i ∩ I.H j).card ≤ 1))

structure Cfg where
  X : Fin 10 → Finset (Fin 11)
  Y : Fin 11 → Finset (Fin 11)

inductive Part
  | u
  | s (i : Fin 10)
  | t (w : Fin 11)

def part (a : Fin 22) : Part :=
  if h0 : a.val = 0 then .u
  else if h1 : a.val ≤ 10 then .s ⟨a.val - 1, by omega⟩ else .t ⟨a.val - 11, by omega⟩

def sv (i : Fin 10) : Fin 22 := ⟨i.val + 1, by omega⟩
def tv (w : Fin 11) : Fin 22 := ⟨w.val + 11, by omega⟩

def rel (I : Inst) (cfg : Cfg) : Part → Part → Bool
  | .u, .s _ => true
  | .s _, .u => true
  | .s i, .s j => decide (j ∈ I.H i)
  | .s i, .t w => decide (w ∈ cfg.X i)
  | .t w, .s i => decide (w ∈ cfg.X i)
  | .t w, .t v => decide (v ∈ cfg.Y w)
  | _, _ => false

def graphOf (I : Inst) (cfg : Cfg) : SimpleGraph (Fin 22) where
  Adj a b := a ≠ b ∧ rel I cfg (part a) (part b) = true ∧ rel I cfg (part b) (part a) = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (I : Inst) (cfg : Cfg) : DecidableRel (graphOf I cfg).Adj := fun a b => by
  unfold graphOf; infer_instance

def Real (I : Inst) (cfg : Cfg) : Prop :=
  Valid (graphOf I cfg) ∧ (∀ v, 8 ≤ (graphOf I cfg).degree v ∧ (graphOf I cfg).degree v ≤ 10) ∧
    ∀ i, degR (graphOf I cfg) (sv i) = (I.d i : ℤ)

def codeg (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] (a b : Fin 22) : ℕ :=
  (G.neighborFinset a ∩ G.neighborFinset b).card

def FactT (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] : Prop :=
  ∀ a b, G.Adj a b → (G.degree a = 10 ∨ G.degree b = 10) → codeg G a b = 3

def FactD (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj] : Prop :=
  ∀ a b, G.Adj a b → (G.degree a = 10 ∨ G.degree b = 10) → 2 ≤ codeg G a b

def Cfg.M (cfg : Cfg) (w : Fin 11) : Finset (Fin 10) := univ.filter fun i => w ∈ cfg.X i

def Cfg.Yr (cfg : Cfg) (w : Fin 11) : Finset (Fin 11) := univ.filter fun v => v ≠ w ∧ v ∈ cfg.Y w ∧ w ∈ cfg.Y v

def FactP1 (I : Inst) (cfg : Cfg) : Prop :=
  ∀ i, I.e i = 0 → ∀ w ∈ cfg.X i, (I.H i ∩ cfg.M w).card = 1

def FactOK (I : Inst) (cfg : Cfg) : Prop :=
  (I.fact = 1 → FactD (graphOf I cfg)) ∧ (I.fact = 2 → FactT (graphOf I cfg)) ∧
    (I.fact = 3 → FactT (graphOf I cfg) ∧ FactP1 I cfg)

def RootOK (I : Inst) (cfg : Cfg) : Prop := I.pet = true → IsLexRoot (graphOf I cfg) 0

structure Tab where
  lo : Fin 10 → Fin 10 → ℕ
  hi : Fin 10 → Fin 10 → ℕ
  okmf : ℕ → Finset (Finset (Fin 10))

def TabSound (I : Inst) (tab : Tab) : Prop :=
  ∀ cfg, Real I cfg → FactOK I cfg →
    (∀ i j, i ≠ j → tab.lo i j ≤ (cfg.X i ∩ cfg.X j).card ∧ (cfg.X i ∩ cfg.X j).card ≤ tab.hi i j) ∧
    ∀ w, cfg.M w ∈ tab.okmf ((cfg.M w).card + (cfg.Yr w).card)

structure State where
  P : Finset (Fin 10)
  X : Fin 10 → Finset (Fin 11)

def s0 : State := ⟨∅, fun _ => ∅⟩

def State.place (s : State) (r : Fin 10) (x : Finset (Fin 11)) : State :=
  ⟨insert r s.P, Function.update s.X r x⟩

def State.col (s : State) (w : Fin 11) : Finset (Fin 10) := s.P.filter fun i => w ∈ s.X i

def Extends (s : State) (cfg : Cfg) : Prop := ∀ i ∈ s.P, cfg.X i = s.X i

def TieOK (s : State) (x : Finset (Fin 11)) : Prop :=
  ∀ w : Fin 11, ∀ h : w.val + 1 < 11, (∀ i ∈ s.P, (w ∈ s.X i ↔ (⟨w.val + 1, h⟩ : Fin 11) ∈ s.X i)) →
    (⟨w.val + 1, h⟩ : Fin 11) ∈ x → w ∈ x

def NodeDead (I : Inst) (tab : Tab) (s : State) : Prop :=

  (∃ j ∉ s.P, ∀ y : Finset (Fin 11), (y.card : ℤ) = I.c j →
      ∃ i ∈ s.P, ¬ (tab.lo i j ≤ (s.X i ∩ y).card ∧ (s.X i ∩ y).card ≤ tab.hi i j)) ∨

  (∃ w : Fin 11, ∀ f ∈ ({8, 9, 10} : Finset ℕ), ∀ m ∈ tab.okmf f, ∃ i ∈ s.P, (i ∈ m ↔ w ∉ s.X i)) ∨

  (∃ i ∈ s.P, ∃ j ∈ s.P, i ≠ j ∧ ¬ (tab.lo i j ≤ (s.X i ∩ s.X j).card ∧ (s.X i ∩ s.X j).card ≤ tab.hi i j)) ∨

  (¬ ∃ t : Fin 11 → ℕ, (∀ w, ∃ f ∈ ({8, 9, 10} : Finset ℕ), ∃ m ∈ tab.okmf f, m.card = t w) ∧
      ((∑ w, t w : ℕ) : ℤ) = ∑ i, I.c i)

def pairs : List (Fin 10 × Fin 10) :=
  (List.finRange 10).flatMap fun j => ((List.finRange 10).filter (·.val < j.val)).map fun i => (i, j)

def inter (s : State) (p : Fin 10 × Fin 10) : Option ℕ :=
  if p.1 ∈ s.P ∧ p.2 ∈ s.P then some (s.X p.1 ∩ s.X p.2).card else none

def lexBelow : List (Option ℕ × Option ℕ) → Bool
  | [] => false
  | (some a, some b) :: rest => if a < b then true else if a = b then lexBelow rest else false
  | _ :: _ => false

def LexBelow (s : State) (σ : Fin 10 → Fin 10) : Prop :=
  lexBelow (pairs.map fun p => (inter s p, inter s (σ p.1, σ p.2))) = true

def AutsOK (I : Inst) (auts : List (Fin 10 → Fin 10)) : Prop :=
  ∀ σ ∈ auts, Function.Bijective σ ∧ (∀ i j, (σ j ∈ I.H (σ i) ↔ j ∈ I.H i)) ∧ ∀ i, I.e (σ i) = I.e i

abbrev Dom := Fin 11 → Finset (Finset (Fin 11))

def D0 (I : Inst) (tab : Tab) (s : State) : Dom := fun w =>
  let M := s.col w
  univ.filter fun Y => w ∉ Y ∧ 4 ≤ Y.card ∧ 8 ≤ M.card + Y.card ∧ M.card + Y.card ≤ 10 ∧
    M ∈ tab.okmf (M.card + Y.card) ∧
    ∀ i : Fin 10,
      if i ∈ M then ((Y ∩ s.X i).card : ℤ) + (M ∩ I.H i).card ≤ 3
      else ((Y \ s.X i).card : ℤ) ≥ 14 - I.d i - M.card + (M ∩ I.H i).card

def Unsupp (_I : Inst) (s : State) (D : Dom) (w : Fin 11) (Y : Finset (Fin 11)) : Prop :=
  let M := s.col w
  ∃ v ≠ w, ∀ Z ∈ D v, (w ∈ Z ↔ v ∉ Y) ∨
      (if v ∈ Y then ((Z ∩ Y).card : ℤ) + (M ∩ s.col v).card > 3
       else ((Z \ Y).card : ℤ) < 14 - M.card - (s.col v).card - Y.card + (M ∩ s.col v).card)

inductive SClosed (I : Inst) (s : State) : Dom → Prop
  | empty (D : Dom) (w : Fin 11) (h : D w = ∅) : SClosed I s D
  | del (D : Dom) (w : Fin 11) (Y : Finset (Fin 11)) (hY : Y ∈ D w) (h : Unsupp I s D w Y)
      (k : SClosed I s (Function.update D w ((D w).erase Y))) : SClosed I s D
  | split (D : Dom) (w : Fin 11) (h : ∀ Y ∈ D w, SClosed I s (Function.update D w {Y})) : SClosed I s D

inductive Closed (I : Inst) (tab : Tab) (auts : List (Fin 10 → Fin 10)) : State → Prop
  | branch (s : State) (r : Fin 10) (hr : r ∉ s.P)
      (h : ∀ x : Finset (Fin 11), (x.card : ℤ) = I.c r → TieOK s x → Closed I tab auts (s.place r x)) :
      Closed I tab auts s
  | dead (s : State) (h : NodeDead I tab s) : Closed I tab auts s
  | lex (s : State) (σ : Fin 10 → Fin 10) (hσ : σ ∈ auts) (h : LexBelow s σ) : Closed I tab auts s
  | stars (s : State) (hfull : s.P = univ) (h : SClosed I s (D0 I tab s)) : Closed I tab auts s

def CheckerSpec {α : Type} (dec : α → Inst × Tab × List (Fin 10 → Fin 10)) (check : α → Bool) : Prop :=
  ∀ a, check a = true → WF (dec a).1 ∧ TabSound (dec a).1 (dec a).2.1 ∧ AutsOK (dec a).1 (dec a).2.2 ∧
    Closed (dec a).1 (dec a).2.1 (dec a).2.2 s0

def ClosedSpec : Prop :=
  ∀ I tab auts, WF I → TabSound I tab → AutsOK I auts → Closed I tab auts s0 →
    ∀ cfg, Real I cfg → FactOK I cfg → False

def CoverSpec (L : List Inst) : Prop :=
  ∀ (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj], Valid G → (∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) →
    (∃ u, G.degree u = 10) → ∃ I ∈ L, ∃ cfg, Real I cfg ∧ FactOK I cfg ∧ RootOK I cfg

def Lex7Spec : Prop :=
  ∀ I, WF I → I.pet = true → (∀ i, I.e i = 0) → ∀ cfg, Real I cfg → FactOK I cfg → RootOK I cfg → False

theorem theorem_T_ten (L : List Inst) (hcov : CoverSpec L)
    (hex : ∀ I ∈ L, ∀ cfg, Real I cfg → FactOK I cfg → RootOK I cfg → False)
    {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj] (hG : Valid G) (h : ∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10)
    (u : Fin 22) (hu : G.degree u = 10) : False := by
  obtain ⟨I, hI, cfg, hr, hf, hroot⟩ := hcov G hG h ⟨u, hu⟩
  exact hex I hI cfg hr hf hroot

end LeapsInBounds.Proofs.BookRamsey4722.Ten
