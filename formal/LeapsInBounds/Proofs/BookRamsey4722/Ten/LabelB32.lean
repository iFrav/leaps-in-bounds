module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk882 : (List.range' 882 13).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk895 : (List.range' 895 6).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk901 : (List.range' 901 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk909 : (List.range' 909 12).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
