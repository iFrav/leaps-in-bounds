module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.LabelQ

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk337 : (List.range' 337 9).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk346 : (List.range' 346 7).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk353 : (List.range' 353 13).all (fun k => Qc k && Qs k) = true := by decide +kernel

theorem blk366 : (List.range' 366 14).all (fun k => Qc k && Qs k) = true := by decide +kernel

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Tabs
