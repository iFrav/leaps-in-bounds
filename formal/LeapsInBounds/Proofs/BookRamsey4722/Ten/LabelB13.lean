module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk56 : (List.range' 56 3).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk59 : (List.range' 59 4).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk63 : (List.range' 63 3).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk66 : (List.range' 66 4).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
