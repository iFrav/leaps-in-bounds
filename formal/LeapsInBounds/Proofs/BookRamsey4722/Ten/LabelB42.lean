module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk1336 : (List.range' 1336 10).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1346 : (List.range' 1346 10).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1356 : (List.range' 1356 14).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1370 : (List.range' 1370 9).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
