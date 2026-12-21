module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD03

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T03

set_option maxRecDepth 100000

theorem c0 : ChunkSpec RL s 0 (T.getD 0 []) := Or.inl (by decide +kernel)
theorem n1 : (rowCands (qOf s) (pfx (qOf s) 3 1) 3).length = 10 := by decide +kernel
theorem c1_0 : subOK RL s 1 0 ((T.getD 1 []).getD 0 []) = true := by decide +kernel
theorem c1_1 : subOK RL s 1 1 ((T.getD 1 []).getD 1 []) = true := by decide +kernel
theorem c1_2 : subOK RL s 1 2 ((T.getD 1 []).getD 2 []) = true := by decide +kernel
theorem c1_3 : subOK RL s 1 3 ((T.getD 1 []).getD 3 []) = true := by decide +kernel
theorem c1_4 : subOK RL s 1 4 ((T.getD 1 []).getD 4 []) = true := by decide +kernel
theorem c1_5 : subOK RL s 1 5 ((T.getD 1 []).getD 5 []) = true := by decide +kernel
theorem c1_6 : subOK RL s 1 6 ((T.getD 1 []).getD 6 []) = true := by decide +kernel
theorem c1_7 : subOK RL s 1 7 ((T.getD 1 []).getD 7 []) = true := by decide +kernel
theorem c1_8 : subOK RL s 1 8 ((T.getD 1 []).getD 8 []) = true := by decide +kernel
theorem c1_9 : subOK RL s 1 9 ((T.getD 1 []).getD 9 []) = true := by decide +kernel
theorem c1 : ChunkSpec RL s 1 (T.getD 1 []) := by
  refine Or.inr fun i hi => ?_
  rw [n1] at hi
  match i, hi with
  | 0, _ => exact c1_0
  | 1, _ => exact c1_1
  | 2, _ => exact c1_2
  | 3, _ => exact c1_3
  | 4, _ => exact c1_4
  | 5, _ => exact c1_5
  | 6, _ => exact c1_6
  | 7, _ => exact c1_7
  | 8, _ => exact c1_8
  | 9, _ => exact c1_9
  | n + 10, h => omega
theorem c2 : ChunkSpec RL s 2 (T.getD 2 []) := Or.inl (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T03
