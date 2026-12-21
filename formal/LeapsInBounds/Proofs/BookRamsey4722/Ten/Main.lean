module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.Glue
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.TabsColsum
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsLowBit
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverL
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.RowsStepOK
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Lex7

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten

open LeapsInBounds.Proofs.BookRamseyGen Finset Chunk Rows Tabs

set_option linter.concreteInstances false

def TheoremTTen : Prop :=
  ∀ (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj], Valid G →
    (∀ v, 8 ≤ G.degree v ∧ G.degree v ≤ 10) → ∀ u, G.degree u = 10 → False

def Chunk.Ent.preOk (x : Ent) : Bool :=
  x.keyOK && preOK x.rows x.e x.fact x.LO x.HI x.ok8 x.ok9 x.ok10 x.surv x.Js x.bins x.low

theorem Chunk.Ent.pre_excl {x : Ent} (h : x.preOk = true) :
    ∀ cfg, Real (Chunk.instOfKey x.key) cfg → FactOK (Chunk.instOfKey x.key) cfg → False := by
  obtain ⟨hk, hp⟩ := Bool.and_eq_true_iff.1 h
  rw [← Ent.inst_key hk]
  exact pre_sound hp

theorem pre_excl {bs : List Blk} (pres : List Ent) (hpres : ∀ x ∈ pres, x.preOk = true) (kPet : ℕ)
    (hpet : WF (Chunk.instOfKey kPet) ∧ (Chunk.instOfKey kPet).pet = true ∧ ∀ i, (Chunk.instOfKey kPet).e i = 0)
    (hL7 : Lex7Spec) (hcase : ∀ k ∈ preKeys bs, k = kPet ∨ ∃ x ∈ pres, x.key = k) :
    ∀ k ∈ preKeys bs, ∀ cfg, Real (Chunk.instOfKey k) cfg → FactOK (Chunk.instOfKey k) cfg → RootOK (Chunk.instOfKey k) cfg →
      False := by
  intro k hk cfg hr hf hroot
  rcases hcase k hk with rfl | ⟨x, hx, rfl⟩
  · exact hL7 _ hpet.1 hpet.2.1 hpet.2.2 cfg hr hf hroot
  · exact Chunk.Ent.pre_excl (hpres x hx) cfg hr hf

theorem theorem_T (L : List Inst) (bs : List Blk) (pres : List Ent) (kPet : ℕ)
    (hcov : CoverSpec L)
    (hL : ∀ I ∈ L, ∃ k ∈ (bs.map Blk.keys).flatten, I = Chunk.instOfKey k)
    (hb : AllB bs)
    (hpres : ∀ x ∈ pres, x.preOk = true)
    (hpet : WF (Chunk.instOfKey kPet) ∧ (Chunk.instOfKey kPet).pet = true ∧ ∀ i, (Chunk.instOfKey kPet).e i = 0)
    (hL7 : Lex7Spec)
    (hcase : ∀ k ∈ preKeys bs, k = kPet ∨ ∃ x ∈ pres, x.key = k)
    (hlb : LowBitStmt) (hS : StepOK) : TheoremTTen := by
  intro G _ hG h u hu
  refine theorem_T_ten L hcov (fun I hI cfg hr hf hroot => ?_) hG h u hu
  obtain ⟨k, hk, rfl⟩ := hL I hI
  exact keys_excl (rowsSpec hlb hS) closedSpec hb (pre_excl pres hpres kPet hpet hL7 hcase) k hk cfg hr hf hroot

def kPet : ℕ := 1427 * 65536

theorem pet_key : WF (Chunk.instOfKey kPet) ∧ (Chunk.instOfKey kPet).pet = true ∧ ∀ i, (Chunk.instOfKey kPet).e i = 0 := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  show WF (instOf (keyRows (masksOf 1427) (labsOf 0)) (labsOf 0) (factOf 1427))
  exact wf_of (by decide +kernel) (by decide +kernel)

theorem keys_of_eq {ks : List ℕ} {bs : List Blk} (hkeys : (bs.map Blk.keys).flatten = ks) :
    ∀ I ∈ ks.map Chunk.instOfKey, ∃ k ∈ (bs.map Blk.keys).flatten, I = Chunk.instOfKey k := by
  intro I hI
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hI
  exact ⟨k, hkeys ▸ hk, rfl⟩

theorem theorem_T' (ks : List ℕ) (bs : List Blk) (pres : List Ent)
    (hcov : CoverSpec (ks.map Chunk.instOfKey))
    (hkeys : (bs.map Blk.keys).flatten = ks)
    (hb : AllB bs)
    (hpres : ∀ x ∈ pres, x.preOk = true)
    (hcase : ∀ k ∈ preKeys bs, k = kPet ∨ ∃ x ∈ pres, x.key = k)
    (hL7 : Lex7Spec) (hS : StepOK) : TheoremTTen :=
  theorem_T _ bs pres kPet hcov (keys_of_eq hkeys) hb hpres pet_key hL7 hcase lowBitStmt hS

theorem instOfKey_eq : Chunk.instOfKey = Ten.instOfKey := rfl

theorem theorem_T'' (bs : List Blk) (pres : List Ent)
    (hcov : CoverSpec L)
    (hkeys : (bs.map Blk.keys).flatten = LKeys)
    (hb : AllB bs)
    (hpres : ∀ x ∈ pres, x.preOk = true)
    (hcase : ∀ k ∈ preKeys bs, k = kPet ∨ ∃ x ∈ pres, x.key = k)
    : TheoremTTen :=
  theorem_T' LKeys bs pres (by rw [instOfKey_eq]; exact hcov) hkeys hb hpres hcase lex7Spec Rows.stepOK

end LeapsInBounds.Proofs.BookRamsey4722.Ten
