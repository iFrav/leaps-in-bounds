module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk0 : (List.range' 0 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1 : (List.range' 1 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk2 : (List.range' 2 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk3 : (List.range' 3 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
