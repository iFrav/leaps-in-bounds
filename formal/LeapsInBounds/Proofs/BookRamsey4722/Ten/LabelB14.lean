module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk70 : (List.range' 70 10).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk80 : (List.range' 80 9).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk89 : (List.range' 89 7).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk96 : (List.range' 96 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
