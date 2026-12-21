module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem hc33 : Qc 33 = true := by decide +kernel

theorem hs33_0 : repSurv (G10.tagOf.getD 33 0) sv33_0 (autsD.getD 33 []) = true := by decide +kernel

theorem hs33_1 : repSurv (G10.tagOf.getD 33 0) sv33_1 (autsD.getD 33 []) = true := by decide +kernel

theorem hs33_2 : repSurv (G10.tagOf.getD 33 0) sv33_2 (autsD.getD 33 []) = true := by decide +kernel

theorem hs33_3 : repSurv (G10.tagOf.getD 33 0) sv33_3 (autsD.getD 33 []) = true := by decide +kernel

theorem hs33 : Qs 33 = true := by
  show repSurv _ (survD.getD 33 []) _ = true
  rw [show survD.getD 33 [] = sv33_0 ++ sv33_1 ++ sv33_2 ++ sv33_3 from rfl]
  simp only [repSurv_append, hs33_0, hs33_1, hs33_2, hs33_3, Bool.and_self]

theorem blk33 : (List.range' 33 1).all (fun k => Qc k && Qs k) = true := by
  simp [hc33, hs33]

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
