module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hc19 : Qc 19 = true := by decide +kernel

theorem hs19_0 : repSurv (G10.tagOf.getD 19 0) sv19_0 (autsD.getD 19 []) = true := by decide +kernel

theorem hs19_1 : repSurv (G10.tagOf.getD 19 0) sv19_1 (autsD.getD 19 []) = true := by decide +kernel

theorem hs19 : Qs 19 = true := by
  show repSurv _ (survD.getD 19 []) _ = true
  rw [show survD.getD 19 [] = sv19_0 ++ sv19_1 from rfl]
  simp only [repSurv_append, hs19_0, hs19_1, Bool.and_self]

theorem blk19 : (List.range' 19 1).all (fun k => Qc k && Qs k) = true := by
  simp [hc19, hs19]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
