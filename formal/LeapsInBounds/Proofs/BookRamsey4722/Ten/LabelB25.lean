module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk592 : (List.range' 592 9).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk601 : (List.range' 601 6).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk607 : (List.range' 607 9).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk616 : (List.range' 616 12).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
