module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD04

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T04

set_option maxRecDepth 100000

theorem c0 : ChunkSpec RL s 0 (T.getD 0 []) := Or.inl (by decide +kernel)
theorem c1 : ChunkSpec RL s 1 (T.getD 1 []) := Or.inl (by decide +kernel)
theorem c2 : ChunkSpec RL s 2 (T.getD 2 []) := Or.inl (by decide +kernel)
theorem c3 : ChunkSpec RL s 3 (T.getD 3 []) := Or.inl (by decide +kernel)
theorem n4 : (rowCands (qOf s) (pfx (qOf s) 3 4) 3).length = 8 := by decide +kernel
theorem c4_0 : subOK RL s 4 0 ((T.getD 4 []).getD 0 []) = true := by decide +kernel
theorem c4_1 : subOK RL s 4 1 ((T.getD 4 []).getD 1 []) = true := by decide +kernel
theorem c4_2 : subOK RL s 4 2 ((T.getD 4 []).getD 2 []) = true := by decide +kernel
theorem c4_3 : subOK RL s 4 3 ((T.getD 4 []).getD 3 []) = true := by decide +kernel
theorem c4_4 : subOK RL s 4 4 ((T.getD 4 []).getD 4 []) = true := by decide +kernel
theorem c4_5 : subOK RL s 4 5 ((T.getD 4 []).getD 5 []) = true := by decide +kernel
theorem c4_6 : subOK RL s 4 6 ((T.getD 4 []).getD 6 []) = true := by decide +kernel
theorem c4_7 : subOK RL s 4 7 ((T.getD 4 []).getD 7 []) = true := by decide +kernel
theorem c4 : ChunkSpec RL s 4 (T.getD 4 []) := by
  refine Or.inr fun i hi => ?_
  rw [n4] at hi
  match i, hi with
  | 0, _ => exact c4_0
  | 1, _ => exact c4_1
  | 2, _ => exact c4_2
  | 3, _ => exact c4_3
  | 4, _ => exact c4_4
  | 5, _ => exact c4_5
  | 6, _ => exact c4_6
  | 7, _ => exact c4_7
  | n + 8, h => omega
theorem c5 : ChunkSpec RL s 5 (T.getD 5 []) := Or.inl (by decide +kernel)
theorem c6 : ChunkSpec RL s 6 (T.getD 6 []) := Or.inl (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T04
