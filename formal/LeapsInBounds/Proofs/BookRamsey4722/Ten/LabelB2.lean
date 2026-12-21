module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk9 : (List.range' 9 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk10 : (List.range' 10 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk11 : (List.range' 11 2).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk13 : (List.range' 13 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
