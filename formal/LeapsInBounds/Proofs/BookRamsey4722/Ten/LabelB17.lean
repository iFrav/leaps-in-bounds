module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk193 : (List.range' 193 10).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk203 : (List.range' 203 9).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk212 : (List.range' 212 11).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk223 : (List.range' 223 7).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
