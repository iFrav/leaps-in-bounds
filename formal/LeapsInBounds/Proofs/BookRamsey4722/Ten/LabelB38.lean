module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk1178 : (List.range' 1178 7).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1185 : (List.range' 1185 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1193 : (List.range' 1193 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1201 : (List.range' 1201 12).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
