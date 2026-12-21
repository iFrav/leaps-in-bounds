module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk380 : (List.range' 380 15).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk395 : (List.range' 395 12).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk407 : (List.range' 407 14).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk421 : (List.range' 421 12).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
