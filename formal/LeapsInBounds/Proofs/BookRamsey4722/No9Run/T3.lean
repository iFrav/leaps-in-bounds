module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Cls
public import LeapsInBounds.Proofs.BookRamsey4722.No9Run.D3
public import LeapsInBounds.Proofs.BookRamsey4722.No9Run.U
public import LeapsInBounds.Proofs.BookRamsey4722.No9TaskSound

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9B.N3

def tabs : List (List Nat) := [
 [0x876543210],
 [0x1876543210, 0x123456780, 0x2876543210, 0x3876543210, 0x2875643120, 0x3875643120, 0x124356780, 0x3876534210, 0x3875634120, 0x4876543210],
 [0x876542130, 0x2875642130, 0x3875642130, 0x3134528670, 0x134258670, 0x4768542310, 0x3765824130, 0x854761320, 0x3362184750, 0x3236718450, 0x3362185740, 0x3236718540, 0x236178540, 0x4163254870],
 [0x1876254310, 0x3872654130, 0x3872645130, 0x4876245310, 0x3872653140, 0x4768235410, 0x3762835140, 0x4164352870, 0x4165432870, 0x5876543210]]

abbrev S (k : Nat) : Prop := No9G.clsChunk qQ3 (recsQ3.map Rec.L) 3 k ((tabs.getD k []).map unT) = true

theorem s0 : S 0 := by decide +kernel
theorem s1 : S 1 := by decide +kernel
theorem s2 : S 2 := by decide +kernel
theorem s3 : S 3 := by decide +kernel

theorem nch : (No9G.genL qQ3 3).length = 4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cls : ∀ k < 4, S k := fun k hk => No9.upto_get S 4 0 ⟨s0, s1, s2, s3, trivial⟩ k (Nat.zero_le _) (by omega)

end LeapsInBounds.Proofs.BookRamsey4722.No9B.N3
