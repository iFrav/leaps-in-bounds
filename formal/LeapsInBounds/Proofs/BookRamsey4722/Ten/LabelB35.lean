module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk1026 : (List.range' 1026 9).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1035 : (List.range' 1035 10).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1045 : (List.range' 1045 13).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1058 : (List.range' 1058 11).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
