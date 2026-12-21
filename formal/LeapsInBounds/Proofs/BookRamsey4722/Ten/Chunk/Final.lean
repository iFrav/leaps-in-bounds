module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.Pre

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.Final
open LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.Pre LeapsInBounds.Proofs.BookRamsey4722.Ten

theorem hcase_of {bs : List Blk} {pres : List Ent} {kp : ℕ}
    (h : (preKeys bs).filter (fun k => k != kp) = pres.map Ent.key) :
    ∀ k ∈ preKeys bs, k = kp ∨ ∃ x ∈ pres, x.key = k := by
  intro k hk
  by_cases e : k = kp
  · exact Or.inl e
  · right
    have : k ∈ (preKeys bs).filter (fun k => k != kp) := List.mem_filter.2 ⟨hk, by simpa using e⟩
    rw [h] at this
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 this
    exact ⟨x, hx, rfl⟩

theorem hcase : ∀ k ∈ preKeys allBs, k = kPet ∨ ∃ x ∈ pres, x.key = k := hcase_of (by decide +kernel)

theorem hkeys : (allBs.map Blk.keys).flatten = LKeys := by decide +kernel

theorem theorem_T_ten_final (hcov : CoverSpec L) : TheoremTTen :=
  theorem_T'' allBs pres hcov hkeys allBs_ok pres_ok hcase

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.Final
