module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk148 : (List.range' 148 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk156 : (List.range' 156 10).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk166 : (List.range' 166 17).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk183 : (List.range' 183 10).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
