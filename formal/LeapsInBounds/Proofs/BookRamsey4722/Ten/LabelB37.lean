module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk1122 : (List.range' 1122 26).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1148 : (List.range' 1148 12).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1160 : (List.range' 1160 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1168 : (List.range' 1168 10).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
