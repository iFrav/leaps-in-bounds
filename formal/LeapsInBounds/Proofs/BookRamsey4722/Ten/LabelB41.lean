module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk1288 : (List.range' 1288 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1296 : (List.range' 1296 16).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1312 : (List.range' 1312 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1320 : (List.range' 1320 16).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
