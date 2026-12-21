module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hc32 : Qc 32 = true := by decide +kernel

theorem hs32_0 : repSurv (G10.tagOf.getD 32 0) sv32_0 (autsD.getD 32 []) = true := by decide +kernel

theorem hs32_1 : repSurv (G10.tagOf.getD 32 0) sv32_1 (autsD.getD 32 []) = true := by decide +kernel

theorem hs32 : Qs 32 = true := by
  show repSurv _ (survD.getD 32 []) _ = true
  rw [show survD.getD 32 [] = sv32_0 ++ sv32_1 from rfl]
  simp only [repSurv_append, hs32_0, hs32_1, Bool.and_self]

theorem blk32 : (List.range' 32 1).all (fun k => Qc k && Qs k) = true := by
  simp [hc32, hs32]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
