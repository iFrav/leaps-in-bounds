module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk1246 : (List.range' 1246 10).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1256 : (List.range' 1256 9).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1265 : (List.range' 1265 11).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk1276 : (List.range' 1276 12).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
