module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.TabsMask
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.Defs
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.AutsOK
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsTop

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk

open Finset Rows Tabs

def instOfKey (x : ℕ) : Inst :=
  instOf (keyRows (masksOf (x / 65536)) (labsOf (x % 65536))) (labsOf (x % 65536)) (factOf (x / 65536))

def Ent.inst (x : Ent) : Inst := instOf x.rows x.e x.fact

def Ent.tab (x : Ent) : Tab := tabOf x.LO x.HI x.ok8 x.ok9 x.ok10

theorem Ent.inst_key {x : Ent} (h : x.keyOK = true) : x.inst = instOfKey x.key := by
  simp only [Ent.keyOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨he, hf⟩, ha⟩ := h
  simp only [Ent.inst, instOfKey, instOf, he, hf]
  congr 1
  funext i
  exact ha i i.isLt

def Ent.autsD (x : Ent) : List (Fin 10 → Fin 10) := autsOf x.auts

def StepOK : Prop := ∀ (x : Ent) (sx sn : List (Nat × Nat)), x.ok = true →
  ∃ S : StepSpec (x.datW sx sn) x.inst x.tab x.autsD, S.Enc x.s0 s0

def RowsSpec : Prop := ∀ x : Ent, x.Good → AutsOK x.inst x.autsD ∧ Closed x.inst x.tab x.autsD s0

theorem rowsSpec (hlb : LowBitStmt) (hS : StepOK) : RowsSpec := by
  intro x hx
  obtain ⟨hok, hsx, hpc⟩ := hx
  obtain ⟨-, -, -, -, -, ha, hc⟩ := Ent.ok_fields hok
  refine ⟨auts_sound ha, ?_⟩
  have hSN : ∀ key ∈ (x.datW x.sx (x.pcs.map Pc.key)).SN, Closed x.inst x.tab x.autsD (stateOf key) := by
    intro key hk
    obtain ⟨pc, hpcm, rfl⟩ := List.mem_map.1 hk
    obtain ⟨hpo, hpsx⟩ := pcOk_mem hpc pc hpcm
    obtain ⟨S, hE⟩ := hS x pc.sx [] hok
    exact checkK_closed hlb S rfl (sxOk_mem hpsx) (fun _ h => absurd h List.not_mem_nil) hE hpo
  obtain ⟨S, hE⟩ := hS x x.sx (x.pcs.map Pc.key) hok
  exact check_closed hlb S rfl (sxOk_mem hsx) hSN hE hc

theorem good_sound (hR : RowsSpec) {x : Ent} (hx : x.Good) :
    WF x.inst ∧ TabSound x.inst x.tab ∧ AutsOK x.inst x.autsD ∧ Closed x.inst x.tab x.autsD s0 := by
  obtain ⟨hw, ht⟩ := tab_sound' (Ent.ok_fields hx.1).2.2.2.2.1
  obtain ⟨ha, hc⟩ := hR x hx
  exact ⟨hw, ht, ha, hc⟩

theorem checkerSpec (hR : RowsSpec) :
    CheckerSpec (fun x : Ent => (x.inst, x.tab, x.autsD)) (fun x => x.ok && x.sx.isEmpty && x.pcs.isEmpty) := by
  intro x hx
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hx
  obtain ⟨⟨h1, h2⟩, h3⟩ := hx
  refine good_sound hR ⟨h1, ?_, ?_⟩
  · rw [h2]; trivial
  · rw [h3]; trivial

theorem ent_excl (hR : RowsSpec) (hC : ClosedSpec) {x : Ent} (hx : x.Good) :
    ∀ cfg, Real x.inst cfg → FactOK x.inst cfg → False := by
  obtain ⟨hw, ht, ha, hc⟩ := good_sound hR hx
  exact hC _ _ _ hw ht ha hc

theorem list_excl (hR : RowsSpec) (hC : ClosedSpec) {l : List Ent} (hl : AllOk l) :
    ∀ I ∈ l.map Ent.inst, ∀ cfg, Real I cfg → FactOK I cfg → RootOK I cfg → False := by
  intro I hI cfg hr hf _
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hI
  exact ent_excl hR hC (allOk_mem hl x hx) cfg hr hf

theorem key_cases : ∀ {bs : List Blk}, AllB bs → ∀ k ∈ (bs.map Blk.keys).flatten,
    (∃ x : Ent, x.Good ∧ x.key = k) ∨ k ∈ preKeys bs
  | [], _, k, hk => by simp at hk
  | b :: bs, ⟨h1, h2⟩, k, hk => by
    rw [List.map_cons, List.flatten_cons, List.mem_append] at hk
    rcases hk with hk | hk
    · cases b with
      | r es =>
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
        exact Or.inl ⟨x, allOk_mem h1 x hx, rfl⟩
      | p ks =>
        right; simp only [preKeys, List.map_cons, List.flatten_cons, Blk.pre, List.mem_append]; exact Or.inl hk
    · rcases key_cases h2 k hk with h | h
      · exact Or.inl h
      · right; simp only [preKeys, List.map_cons, List.flatten_cons, List.mem_append] at h ⊢; exact Or.inr h

theorem keys_excl (hR : RowsSpec) (hC : ClosedSpec) {bs : List Blk} (hb : AllB bs)
    (hpre : ∀ k ∈ preKeys bs, ∀ cfg, Real (instOfKey k) cfg → FactOK (instOfKey k) cfg → RootOK (instOfKey k) cfg → False) :
    ∀ k ∈ (bs.map Blk.keys).flatten, ∀ cfg, Real (instOfKey k) cfg → FactOK (instOfKey k) cfg →
      RootOK (instOfKey k) cfg → False := by
  intro k hk cfg hr hf hroot
  rcases key_cases hb k hk with ⟨x, hx, rfl⟩ | h
  · have hk' : x.keyOK = true := (Ent.ok_fields hx.1).1
    rw [← Ent.inst_key hk'] at hr hf
    exact ent_excl hR hC hx cfg hr hf
  · exact hpre k h cfg hr hf hroot

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk
