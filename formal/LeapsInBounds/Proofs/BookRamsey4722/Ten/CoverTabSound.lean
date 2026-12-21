module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTab
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10

open Finset

theorem sum_range10 (f : ℕ → ℕ) : ((List.range 10).map f).sum = ∑ k : Fin 10, f k := by
  rw [← Finset.sum_range, Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

variable (H : SimpleGraph (Fin 10)) [DecidableRel H.Adj]

theorem degL_pre (i : Fin 10) : degL (pre H 10) i = H.degree i := by
  rw [degL, sum_range10]
  simp only [adjL_pre H i]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter]

theorem cmL_pre (i j : Fin 10) :
    cmL (pre H 10) i j = (univ.filter fun k => H.Adj i k ∧ H.Adj j k).card := by
  rw [cmL, sum_range10, card_filter]
  refine sum_congr rfl fun k _ => ?_
  rw [adjL_pre H i k, adjL_pre H j k]
  split_ifs <;> simp_all

theorem ent_of (R : List ℕ) {E : List (List ℕ)} {tab : List ℕ} {L : List ℕ} (hlen : E.length = tab.length)
    (hall : ∀ p ∈ E.zip tab, entOK R p.1 p.2 = true) (hm : L ∈ E) : ∃ x, entOK R L x = true := by
  obtain ⟨idx, hidx, he⟩ := List.getElem_of_mem hm
  have hidx' : idx < tab.length := hlen ▸ hidx
  have hz : (E.zip tab)[idx]'(by simp [hidx, hidx']) ∈ E.zip tab := List.getElem_mem _
  have hent := hall _ hz
  simp only [List.getElem_zip, he] at hent
  exact ⟨_, hent⟩

theorem tab_sound (R : List ℕ) (s : List ℕ) (T : List (List (List ℕ))) (hT : TabSpec R s T)
    (hc : L2.CanonFrom (fun j : Fin 10 => ty (qOf s) j) H 0 10) (hd : ∀ v : Fin 10, H.degree v + ty (qOf s) v = 3) :
    (∃ i j : Fin 10, i ≠ j ∧ ¬ H.Adj i j ∧
        H.degree i + H.degree j < 2 + (univ.filter fun k => H.Adj i k ∧ H.Adj j k).card) ∨
      ∃ r < R.length, ∃ τ : Equiv.Perm (Fin 10), ∀ i j : Fin 10,
        H.Adj (τ i) (τ j) ↔ (R.getD r 0).testBit (10 * i.val + j.val) := by
  obtain ⟨k, hk, -, hm⟩ := chunk_complete H (qOf s) hc hd 3 (by norm_num)
  obtain ⟨x, hent⟩ : ∃ x, entOK R (pre H 10) x = true := by
    rcases hT k hk with hck | hsub
    · unfold chunkOK at hck
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hck
      exact ent_of R hck.1 hck.2 hm
    · rw [show (10 - 3 : ℕ) = 6 + 1 from rfl, ext, List.mem_flatMap] at hm
      obtain ⟨m, hmc, hm'⟩ := hm
      obtain ⟨j, hj, hjm⟩ := List.getElem_of_mem hmc
      have hck := hsub j hj
      have hmj : (rowCands (qOf s) (pfx (qOf s) 3 k) 3).getD j 0 = m := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hjm]
      unfold subOK at hck
      rw [hmj] at hck
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hck
      exact ent_of R hck.1 hck.2 hm'
  unfold entOK at hent
  split_ifs at hent with hx
  · left
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hent
    obtain ⟨⟨⟨⟨hi, hj⟩, hij⟩, hadj⟩, hlt⟩ := hent
    refine ⟨⟨x / 16, hi⟩, ⟨x % 16, hj⟩, fun h => hij (congrArg Fin.val h), fun h => ?_, ?_⟩
    · have := adjL_pre H ⟨x / 16, hi⟩ ⟨x % 16, hj⟩
      simp only [h, ite_true] at this
      omega
    · have h1 := degL_pre H ⟨x / 16, hi⟩
      have h2 := degL_pre H ⟨x % 16, hj⟩
      have h3 := cmL_pre H ⟨x / 16, hi⟩ ⟨x % 16, hj⟩
      simp only at h1 h2 h3
      omega
  · right
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq] at hent
    obtain ⟨⟨⟨hr, hlt⟩, hinj⟩, hbits⟩ := hent
    let f : Fin 10 → Fin 10 := fun i => ⟨tauX x i, hlt i i.isLt⟩
    have finj : Function.Injective f := fun a b h => by
      by_contra hab
      rcases hinj a a.isLt b b.isLt with h' | h'
      · exact hab (Fin.ext h')
      · exact h' (congrArg Fin.val h)
    let τ : Equiv.Perm (Fin 10) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj)
    refine ⟨x / 2 ^ 40 - 1, hr, τ, fun i j => ?_⟩
    have hb := hbits i i.isLt j j.isLt
    have ha := adjL_pre H (f i) (f j)
    simp only [f] at ha
    rw [ha, bit_eq] at hb
    show H.Adj ⟨tauX x i, hlt i i.isLt⟩ ⟨tauX x j, hlt j j.isLt⟩ ↔ _
    split_ifs at hb with h1 h2 h2 <;> simp_all

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10
