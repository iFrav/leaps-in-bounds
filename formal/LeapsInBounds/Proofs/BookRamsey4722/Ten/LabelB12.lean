module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk45 : (List.range' 45 2).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk47 : (List.range' 47 3).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk50 : (List.range' 50 3).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk53 : (List.range' 53 3).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
