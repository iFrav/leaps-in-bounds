module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk921 : (List.range' 921 7).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk928 : (List.range' 928 6).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk934 : (List.range' 934 15).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk949 : (List.range' 949 8).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
