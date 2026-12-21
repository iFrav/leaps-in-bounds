module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk628 : (List.range' 628 9).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk637 : (List.range' 637 9).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk646 : (List.range' 646 11).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk657 : (List.range' 657 13).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
