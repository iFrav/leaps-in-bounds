module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk26 : (List.range' 26 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk27 : (List.range' 27 2).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk29 : (List.range' 29 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
