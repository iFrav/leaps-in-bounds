module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk492 : (List.range' 492 17).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk509 : (List.range' 509 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk517 : (List.range' 517 13).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk530 : (List.range' 530 14).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
