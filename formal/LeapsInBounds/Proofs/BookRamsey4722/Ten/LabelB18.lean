module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk230 : (List.range' 230 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk238 : (List.range' 238 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk246 : (List.range' 246 13).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk259 : (List.range' 259 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
