module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk433 : (List.range' 433 15).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk448 : (List.range' 448 14).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk462 : (List.range' 462 13).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk475 : (List.range' 475 17).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
