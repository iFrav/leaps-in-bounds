module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk104 : (List.range' 104 9).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk113 : (List.range' 113 14).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk127 : (List.range' 127 13).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk140 : (List.range' 140 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
