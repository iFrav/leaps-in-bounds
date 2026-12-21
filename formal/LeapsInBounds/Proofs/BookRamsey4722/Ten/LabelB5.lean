module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk20 : (List.range' 20 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk21 : (List.range' 21 2).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk23 : (List.range' 23 2).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk25 : (List.range' 25 1).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
