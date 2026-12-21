module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverScreen
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverKern
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverFact
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabSound
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab00
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab01
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab02
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab03
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab04
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab05
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab06
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab07
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab08
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab09
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab10
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab11
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab12
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab13
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab14
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab15

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open Finset

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

def maskP (P : ℕ) (i : Fin 10) : ℕ := P / 2 ^ (10 * i.val) % 2 ^ 10

def RR : List (Fin 10 → ℕ) := G10.RL.map maskP

theorem testBit_maskP (P : ℕ) (i j : Fin 10) : (maskP P i).testBit j.val ↔ P.testBit (10 * i.val + j.val) := by
  simp only [maskP, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, j.isLt, decide_true, Bool.true_and]
  rw [Nat.add_comm]

theorem seq_facts : ∀ s ∈ SEQ16, (∀ j : Fin 10, s.getD j.val 0 ≤ 3 ∧ G10.ty (G10.qOf s) j.val = 3 - s.getD j.val 0) ∧
    ∀ c < 4, (univ.filter fun j : Fin 10 => s.getD j.val 0 = c).card = s.count c := by decide

theorem tabs_all : ∀ s ∈ SEQ16, ∃ T, G10.TabSpec G10.RL s T := by
  intro s hs
  simp only [SEQ16, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, G10.T00.ok⟩
  · exact ⟨_, G10.T01.ok⟩
  · exact ⟨_, G10.T02.ok⟩
  · exact ⟨_, G10.T03.ok⟩
  · exact ⟨_, G10.T04.ok⟩
  · exact ⟨_, G10.T05.ok⟩
  · exact ⟨_, G10.T06.ok⟩
  · exact ⟨_, G10.T07.ok⟩
  · exact ⟨_, G10.T08.ok⟩
  · exact ⟨_, G10.T09.ok⟩
  · exact ⟨_, G10.T10.ok⟩
  · exact ⟨_, G10.T11.ok⟩
  · exact ⟨_, G10.T12.ok⟩
  · exact ⟨_, G10.T13.ok⟩
  · exact ⟨_, G10.T14.ok⟩
  · exact ⟨_, G10.T15.ok⟩

theorem card_filter_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n → Prop) [DecidablePred p] :
    (univ.filter fun j => p (σ j)).card = (univ.filter p).card := by
  rw [← card_map σ.toEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun h => ⟨σ.symm x, by simpa using h, by simp⟩⟩

theorem repCover : RepCoverSpec RR := by
  classical
  intro A e hw ⟨cfg, hr⟩
  set I := inst0 A e with hI
  obtain ⟨s, hs, hcnt⟩ := screen hw hr
  obtain ⟨hsf, hsc⟩ := seq_facts s hs
  have hh3 : ∀ i, I.h i ≤ 3 := fun i => by
    have h3 := LeapsInBounds.Proofs.BookRamsey4722.Gen.hS_le hr.1 0 (sv i) (adj_zero_sv i)
    rw [hS_zero_sv hw] at h3
    exact_mod_cast h3

  let s' : Fin 10 → ℕ := fun j => s.getD j.val 0
  have hfib : ∀ c, Fintype.card {a // s' a = c} = Fintype.card {b // I.h b = c} := fun c => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    by_cases hc : c < 4
    · rw [hsc c hc, hcnt c hc]
    · have e1 : (univ.filter fun a => s' a = c) = ∅ :=
        filter_false_of_mem fun a _ h => hc (by have := (hsf a).1; simp only [s'] at h; omega)
      have e2 : (univ.filter fun b => I.h b = c) = ∅ :=
        filter_false_of_mem fun b _ h => hc (by have := hh3 b; omega)
      rw [e1, e2]
  let σ₁ : Equiv.Perm (Fin 10) := Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (hfib c)
  have hσ₁ : ∀ a, I.h (σ₁ a) = s' a := Equiv.ofFiberEquiv_map _

  let Hg : SimpleGraph (Fin 10) :=
    { Adj := fun i j => j ∈ I.H i, symm := ⟨fun i j h => (hw.2.1 i j).1 h⟩, loopless := ⟨fun i h => hw.1 i h⟩ }
  let H1 := L2.rel Hg σ₁
  obtain ⟨π, hπ, hcan⟩ := L2.exists_canon (fun j : Fin 10 => G10.ty (G10.qOf s) j.val) H1
  let H2 := L2.rel H1 π
  let ρ : Equiv.Perm (Fin 10) := π.trans σ₁
  have hadj : ∀ a b, H2.Adj a b ↔ ρ b ∈ I.H (ρ a) := fun a b => Iff.rfl
  have hdeg2 : ∀ a, H2.degree a = I.h (ρ a) := fun a => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    simp only [hadj]
    rw [card_filter_perm ρ (fun b => b ∈ I.H (ρ a))]
    simp [Inst.h]
  have hty : ∀ a, H2.degree a + G10.ty (G10.qOf s) a.val = 3 := fun a => by
    rw [hdeg2]
    have h1 : ρ a = σ₁ (π a) := rfl
    rw [h1, hσ₁]
    have tp := hπ a
    simp only at tp
    rw [← tp, (hsf (π a)).2]
    have := (hsf (π a)).1
    simp only [s']
    omega
  obtain ⟨T, hT⟩ := tabs_all s hs
  rcases G10.tab_sound H2 G10.RL s T hT hcan hty with ⟨i, j, hij, hn, hlt⟩ | ⟨r, hr', τ, hτ⟩
  · exfalso
    have hcm : (univ.filter fun k => H2.Adj i k ∧ H2.Adj j k).card = (I.H (ρ i) ∩ I.H (ρ j)).card := by
      simp only [hadj]
      rw [card_filter_perm ρ (fun b => b ∈ I.H (ρ i) ∧ b ∈ I.H (ρ j))]
      congr 1; ext b; simp
    rw [hdeg2, hdeg2, hcm] at hlt
    have := cut3 hw hr (fun h => hij (ρ.injective h)) (by rw [← hadj]; exact hn)
    omega
  · refine ⟨τ.trans ρ, maskP (G10.RL.getD r 0), ?_, fun i j => ?_⟩
    · exact List.mem_map.2 ⟨_, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr', Option.getD_some]; exact List.getElem_mem _, rfl⟩
    · rw [testBit_maskP, ← hτ, hadj]
      simp [I, inst0, Inst.H, setOf]

theorem cover_L (hB : ∀ H ∈ RR, LabelCoverOK L H) : CoverSpec L :=
  cover_of_kern L (kern_of_reps L RR repCover hB) factCodeOK_L

theorem labels_RR (h : ∀ k < 1430, LabelCoverOK L fun i => G10.RL.getD k 0 / 2 ^ (10 * (i : ℕ)) % 2 ^ 10) :
    ∀ H ∈ RR, LabelCoverOK L H := by
  intro H hH
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hH
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hP
  have := h k (G10.RL_length ▸ hk)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this
  exact this

theorem cover_L' (h : ∀ k < 1430, LabelCoverOK L fun i => G10.RL.getD k 0 / 2 ^ (10 * (i : ℕ)) % 2 ^ 10) :
    CoverSpec L :=
  cover_L (labels_RR h)

end LeapsInBounds.Proofs.BookRamsey4722.Ten
