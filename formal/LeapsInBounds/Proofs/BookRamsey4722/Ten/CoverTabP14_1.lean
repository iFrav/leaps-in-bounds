module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD14

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T14

set_option maxRecDepth 100000

theorem n24 : (rowCands (qOf s) (pfx (qOf s) 3 24) 3).length = 8 := by decide +kernel
theorem c24_0 : subOK RL s 24 0 ((T.getD 24 []).getD 0 []) = true := by decide +kernel
theorem c24_1 : subOK RL s 24 1 ((T.getD 24 []).getD 1 []) = true := by decide +kernel
theorem c24_2 : subOK RL s 24 2 ((T.getD 24 []).getD 2 []) = true := by decide +kernel
theorem c24_3 : subOK RL s 24 3 ((T.getD 24 []).getD 3 []) = true := by decide +kernel
theorem c24_4 : subOK RL s 24 4 ((T.getD 24 []).getD 4 []) = true := by decide +kernel
theorem c24_5 : subOK RL s 24 5 ((T.getD 24 []).getD 5 []) = true := by decide +kernel
theorem c24_6 : subOK RL s 24 6 ((T.getD 24 []).getD 6 []) = true := by decide +kernel
theorem c24_7 : subOK RL s 24 7 ((T.getD 24 []).getD 7 []) = true := by decide +kernel
theorem c24 : ChunkSpec RL s 24 (T.getD 24 []) := by
  refine Or.inr fun i hi => ?_
  rw [n24] at hi
  match i, hi with
  | 0, _ => exact c24_0
  | 1, _ => exact c24_1
  | 2, _ => exact c24_2
  | 3, _ => exact c24_3
  | 4, _ => exact c24_4
  | 5, _ => exact c24_5
  | 6, _ => exact c24_6
  | 7, _ => exact c24_7
  | n + 8, h => omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T14
