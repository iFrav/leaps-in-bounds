module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk34 : (List.range' 34 2).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk36 : (List.range' 36 3).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk39 : (List.range' 39 3).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk42 : (List.range' 42 3).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
