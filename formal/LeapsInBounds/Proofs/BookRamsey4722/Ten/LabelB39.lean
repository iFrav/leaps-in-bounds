module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk1213 : (List.range' 1213 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1221 : (List.range' 1221 10).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1231 : (List.range' 1231 9).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1240 : (List.range' 1240 6).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
