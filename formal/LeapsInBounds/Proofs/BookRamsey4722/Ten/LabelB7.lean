module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hc30 : Qc 30 = true := by decide +kernel

theorem hs30_0 : repSurv (G10.tagOf.getD 30 0) sv30_0 (autsD.getD 30 []) = true := by decide +kernel

theorem hs30_1 : repSurv (G10.tagOf.getD 30 0) sv30_1 (autsD.getD 30 []) = true := by decide +kernel

theorem hs30 : Qs 30 = true := by
  show repSurv _ (survD.getD 30 []) _ = true
  rw [show survD.getD 30 [] = sv30_0 ++ sv30_1 from rfl]
  simp only [repSurv_append, hs30_0, hs30_1, Bool.and_self]

theorem blk30 : (List.range' 30 1).all (fun k => Qc k && Qs k) = true := by
  simp [hc30, hs30]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
