module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk14 : (List.range' 14 2).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk16 : (List.range' 16 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk17 : (List.range' 17 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk18 : (List.range' 18 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
