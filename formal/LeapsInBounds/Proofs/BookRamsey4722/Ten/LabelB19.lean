module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk267 : (List.range' 267 16).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk283 : (List.range' 283 13).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk296 : (List.range' 296 19).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk315 : (List.range' 315 22).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
