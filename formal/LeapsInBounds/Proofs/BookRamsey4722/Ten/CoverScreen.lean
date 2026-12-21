module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverCuts
public import LeapsInBounds.Proofs.BookRamsey4722.TGlue
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverMain

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen LeapsInBounds.Proofs.BookRamsey4722.Gen Finset

set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

def SEQ16 : List (List ℕ) :=
  [[0,0,3,3,3,3,3,3,3,3], [0,1,2,3,3,3,3,3,3,3], [0,2,2,2,3,3,3,3,3,3], [0,2,3,3,3,3,3,3,3,3],
   [1,1,1,3,3,3,3,3,3,3], [1,1,2,2,3,3,3,3,3,3], [1,1,3,3,3,3,3,3,3,3], [1,2,2,2,2,2,2,3,3,3],
   [1,2,2,2,2,3,3,3,3,3], [1,2,2,3,3,3,3,3,3,3], [1,3,3,3,3,3,3,3,3,3], [2,2,2,2,2,2,2,2,3,3],
   [2,2,2,2,2,2,3,3,3,3], [2,2,2,2,3,3,3,3,3,3], [2,2,3,3,3,3,3,3,3,3], [3,3,3,3,3,3,3,3,3,3]]

def hcnt (key k : ℕ) : ℕ := fldN key k + fldN key (4 + k) + fldN key (8 + k)

theorem screen_tab : P552.all (fun key => SEQ16.any fun s => (List.range 4).all fun k => s.count k == hcnt key k) =
    true := by decide +kernel

variable {I : Inst} {cfg : Cfg}

theorem degR_zero : degR (graphOf I cfg) 0 = 10 := by
  unfold degR
  rw [sum22, ar_self, zero_add]
  simp only [ar_zero_sv, ar_zero_tv, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem hS_zero_sv (hI : WF I) (i : Fin 10) : hS (graphOf I cfg) 0 (sv i) = (I.h i : ℤ) := by
  unfold hS
  rw [sum22]
  simp only [ar_sv_zero, ar_self, ar_zero_sv, ar_zero_tv, mul_one, mul_zero, Finset.sum_const_zero, add_zero,
    zero_add, ar_sv_sv hI, Inst.h]
  rw [sum_ind10]

theorem card_nbr (P : Fin 22 → Prop) [DecidablePred P] :
    (univ.filter fun x => (graphOf I cfg).Adj 0 x ∧ P x).card = (univ.filter fun i : Fin 10 => P (sv i)).card := by
  rw [← card_map ⟨sv, fun a b h => sv_inj.1 h⟩]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_map]
  rcases cases22 x with rfl | ⟨k, rfl⟩ | ⟨v, rfl⟩
  · exact ⟨fun h => absurd h.1 ((graphOf I cfg).irrefl), fun ⟨a, _, h⟩ => absurd h (sv_ne_zero a)⟩
  · exact ⟨fun h => ⟨k, h.2, rfl⟩, fun ⟨a, ha, h⟩ => ⟨adj_zero_sv k, sv_inj.1 h ▸ ha⟩⟩
  · exact ⟨fun h => absurd h.1 (not_adj_zero_tv v), fun ⟨a, _, h⟩ => absurd h (sv_ne_tv a v)⟩

theorem screen (hI : WF I) (hr : Real I cfg) :
    ∃ s ∈ SEQ16, ∀ k < 4, s.count k = (univ.filter fun i => I.h i = k).card := by
  have hP := profile_cover hr.1 hr.2.1 0 degR_zero
  obtain ⟨s, hs, hk⟩ := List.any_eq_true.1 (List.all_eq_true.1 screen_tab _ hP)
  refine ⟨s, hs, fun k hk4 => ?_⟩
  have := List.all_eq_true.1 hk k (List.mem_range.2 hk4)
  rw [beq_iff_eq] at this
  rw [this]
  have hlt : ∀ t, profN (graphOf I cfg) 0 t < 16 := fun t => by
    have h1 : profN (graphOf I cfg) 0 t ≤ (univ.filter fun x => (graphOf I cfg).Adj 0 x ∧ True).card :=
      card_le_card fun x => by simp only [mem_filter, mem_univ, true_and, and_true]; exact fun h => h.1
    rw [card_nbr] at h1
    simp at h1; omega
  simp only [hcnt, TGlue.fldN_keyOf _ hlt _ (by omega : k < 12), TGlue.fldN_keyOf _ hlt _ (by omega : 4 + k < 12),
    TGlue.fldN_keyOf _ hlt _ (by omega : 8 + k < 12)]
  simp only [profN]
  rw [card_nbr, card_nbr, card_nbr]
  simp only [card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h0 := hS_nonneg (G := graphOf I cfg) 0 (sv i)
  have h3 := hS_le hr.1 0 (sv i) (adj_zero_sv i)
  have hd := hr.2.1 (sv i)
  rw [hS_zero_sv hI] at h0 h3
  simp only [rootTyp, hS_zero_sv hI, Int.toNat_natCast]
  have : I.h i ≤ 3 := by exact_mod_cast h3
  split_ifs <;> omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten
