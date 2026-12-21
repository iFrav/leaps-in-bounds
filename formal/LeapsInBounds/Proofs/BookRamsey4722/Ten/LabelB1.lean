module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk4 : (List.range' 4 2).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk6 : (List.range' 6 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk7 : (List.range' 7 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk8 : (List.range' 8 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
