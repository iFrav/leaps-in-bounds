module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD06

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T06

set_option maxRecDepth 100000

theorem c0 : ChunkSpec RL s 0 (T.getD 0 []) := Or.inl (by decide +kernel)
theorem c1 : ChunkSpec RL s 1 (T.getD 1 []) := Or.inl (by decide +kernel)
theorem c2 : ChunkSpec RL s 2 (T.getD 2 []) := Or.inl (by decide +kernel)
theorem n3 : (rowCands (qOf s) (pfx (qOf s) 3 3) 3).length = 10 := by decide +kernel
theorem c3_0 : subOK RL s 3 0 ((T.getD 3 []).getD 0 []) = true := by decide +kernel
theorem c3_1 : subOK RL s 3 1 ((T.getD 3 []).getD 1 []) = true := by decide +kernel
theorem c3_2 : subOK RL s 3 2 ((T.getD 3 []).getD 2 []) = true := by decide +kernel
theorem c3_3 : subOK RL s 3 3 ((T.getD 3 []).getD 3 []) = true := by decide +kernel
theorem c3_4 : subOK RL s 3 4 ((T.getD 3 []).getD 4 []) = true := by decide +kernel
theorem c3_5 : subOK RL s 3 5 ((T.getD 3 []).getD 5 []) = true := by decide +kernel
theorem c3_6 : subOK RL s 3 6 ((T.getD 3 []).getD 6 []) = true := by decide +kernel
theorem c3_7 : subOK RL s 3 7 ((T.getD 3 []).getD 7 []) = true := by decide +kernel
theorem c3_8 : subOK RL s 3 8 ((T.getD 3 []).getD 8 []) = true := by decide +kernel
theorem c3_9 : subOK RL s 3 9 ((T.getD 3 []).getD 9 []) = true := by decide +kernel
theorem c3 : ChunkSpec RL s 3 (T.getD 3 []) := by
  refine Or.inr fun i hi => ?_
  rw [n3] at hi
  match i, hi with
  | 0, _ => exact c3_0
  | 1, _ => exact c3_1
  | 2, _ => exact c3_2
  | 3, _ => exact c3_3
  | 4, _ => exact c3_4
  | 5, _ => exact c3_5
  | 6, _ => exact c3_6
  | 7, _ => exact c3_7
  | 8, _ => exact c3_8
  | 9, _ => exact c3_9
  | n + 10, h => omega
theorem n4 : (rowCands (qOf s) (pfx (qOf s) 3 4) 3).length = 10 := by decide +kernel
theorem c4_0 : subOK RL s 4 0 ((T.getD 4 []).getD 0 []) = true := by decide +kernel
theorem c4_1 : subOK RL s 4 1 ((T.getD 4 []).getD 1 []) = true := by decide +kernel
theorem c4_2 : subOK RL s 4 2 ((T.getD 4 []).getD 2 []) = true := by decide +kernel
theorem c4_3 : subOK RL s 4 3 ((T.getD 4 []).getD 3 []) = true := by decide +kernel
theorem c4_4 : subOK RL s 4 4 ((T.getD 4 []).getD 4 []) = true := by decide +kernel
theorem c4_5 : subOK RL s 4 5 ((T.getD 4 []).getD 5 []) = true := by decide +kernel
theorem c4_6 : subOK RL s 4 6 ((T.getD 4 []).getD 6 []) = true := by decide +kernel
theorem c4_7 : subOK RL s 4 7 ((T.getD 4 []).getD 7 []) = true := by decide +kernel
theorem c4_8 : subOK RL s 4 8 ((T.getD 4 []).getD 8 []) = true := by decide +kernel
theorem c4_9 : subOK RL s 4 9 ((T.getD 4 []).getD 9 []) = true := by decide +kernel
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
  | 8, _ => exact c4_8
  | 9, _ => exact c4_9
  | n + 10, h => omega
theorem n5 : (rowCands (qOf s) (pfx (qOf s) 3 5) 3).length = 8 := by decide +kernel
theorem c5_0 : subOK RL s 5 0 ((T.getD 5 []).getD 0 []) = true := by decide +kernel
theorem c5_1 : subOK RL s 5 1 ((T.getD 5 []).getD 1 []) = true := by decide +kernel
theorem c5_2 : subOK RL s 5 2 ((T.getD 5 []).getD 2 []) = true := by decide +kernel
theorem c5_3 : subOK RL s 5 3 ((T.getD 5 []).getD 3 []) = true := by decide +kernel
theorem c5_4 : subOK RL s 5 4 ((T.getD 5 []).getD 4 []) = true := by decide +kernel
theorem c5_5 : subOK RL s 5 5 ((T.getD 5 []).getD 5 []) = true := by decide +kernel
theorem c5_6 : subOK RL s 5 6 ((T.getD 5 []).getD 6 []) = true := by decide +kernel
theorem c5_7 : subOK RL s 5 7 ((T.getD 5 []).getD 7 []) = true := by decide +kernel
theorem c5 : ChunkSpec RL s 5 (T.getD 5 []) := by
  refine Or.inr fun i hi => ?_
  rw [n5] at hi
  match i, hi with
  | 0, _ => exact c5_0
  | 1, _ => exact c5_1
  | 2, _ => exact c5_2
  | 3, _ => exact c5_3
  | 4, _ => exact c5_4
  | 5, _ => exact c5_5
  | 6, _ => exact c5_6
  | 7, _ => exact c5_7
  | n + 8, h => omega
theorem c6 : ChunkSpec RL s 6 (T.getD 6 []) := Or.inl (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T06
