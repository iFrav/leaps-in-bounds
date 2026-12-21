module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD09

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T09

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
theorem c4 : ChunkSpec RL s 4 (T.getD 4 []) := Or.inl (by decide +kernel)
theorem c5 : ChunkSpec RL s 5 (T.getD 5 []) := Or.inl (by decide +kernel)
theorem n6 : (rowCands (qOf s) (pfx (qOf s) 3 6) 3).length = 10 := by decide +kernel
theorem c6_0 : subOK RL s 6 0 ((T.getD 6 []).getD 0 []) = true := by decide +kernel
theorem c6_1 : subOK RL s 6 1 ((T.getD 6 []).getD 1 []) = true := by decide +kernel
theorem c6_2 : subOK RL s 6 2 ((T.getD 6 []).getD 2 []) = true := by decide +kernel
theorem c6_3 : subOK RL s 6 3 ((T.getD 6 []).getD 3 []) = true := by decide +kernel
theorem c6_4 : subOK RL s 6 4 ((T.getD 6 []).getD 4 []) = true := by decide +kernel
theorem c6_5 : subOK RL s 6 5 ((T.getD 6 []).getD 5 []) = true := by decide +kernel
theorem c6_6 : subOK RL s 6 6 ((T.getD 6 []).getD 6 []) = true := by decide +kernel
theorem c6_7 : subOK RL s 6 7 ((T.getD 6 []).getD 7 []) = true := by decide +kernel
theorem c6_8 : subOK RL s 6 8 ((T.getD 6 []).getD 8 []) = true := by decide +kernel
theorem c6_9 : subOK RL s 6 9 ((T.getD 6 []).getD 9 []) = true := by decide +kernel
theorem c6 : ChunkSpec RL s 6 (T.getD 6 []) := by
  refine Or.inr fun i hi => ?_
  rw [n6] at hi
  match i, hi with
  | 0, _ => exact c6_0
  | 1, _ => exact c6_1
  | 2, _ => exact c6_2
  | 3, _ => exact c6_3
  | 4, _ => exact c6_4
  | 5, _ => exact c6_5
  | 6, _ => exact c6_6
  | 7, _ => exact c6_7
  | 8, _ => exact c6_8
  | 9, _ => exact c6_9
  | n + 10, h => omega
theorem n7 : (rowCands (qOf s) (pfx (qOf s) 3 7) 3).length = 14 := by decide +kernel
theorem c7_0 : subOK RL s 7 0 ((T.getD 7 []).getD 0 []) = true := by decide +kernel
theorem c7_1 : subOK RL s 7 1 ((T.getD 7 []).getD 1 []) = true := by decide +kernel
theorem c7_2 : subOK RL s 7 2 ((T.getD 7 []).getD 2 []) = true := by decide +kernel
theorem c7_3 : subOK RL s 7 3 ((T.getD 7 []).getD 3 []) = true := by decide +kernel
theorem c7_4 : subOK RL s 7 4 ((T.getD 7 []).getD 4 []) = true := by decide +kernel
theorem c7_5 : subOK RL s 7 5 ((T.getD 7 []).getD 5 []) = true := by decide +kernel
theorem c7_6 : subOK RL s 7 6 ((T.getD 7 []).getD 6 []) = true := by decide +kernel
theorem c7_7 : subOK RL s 7 7 ((T.getD 7 []).getD 7 []) = true := by decide +kernel
theorem c7_8 : subOK RL s 7 8 ((T.getD 7 []).getD 8 []) = true := by decide +kernel
theorem c7_9 : subOK RL s 7 9 ((T.getD 7 []).getD 9 []) = true := by decide +kernel
theorem c7_10 : subOK RL s 7 10 ((T.getD 7 []).getD 10 []) = true := by decide +kernel
theorem c7_11 : subOK RL s 7 11 ((T.getD 7 []).getD 11 []) = true := by decide +kernel
theorem c7_12 : subOK RL s 7 12 ((T.getD 7 []).getD 12 []) = true := by decide +kernel
theorem c7_13 : subOK RL s 7 13 ((T.getD 7 []).getD 13 []) = true := by decide +kernel
theorem c7 : ChunkSpec RL s 7 (T.getD 7 []) := by
  refine Or.inr fun i hi => ?_
  rw [n7] at hi
  match i, hi with
  | 0, _ => exact c7_0
  | 1, _ => exact c7_1
  | 2, _ => exact c7_2
  | 3, _ => exact c7_3
  | 4, _ => exact c7_4
  | 5, _ => exact c7_5
  | 6, _ => exact c7_6
  | 7, _ => exact c7_7
  | 8, _ => exact c7_8
  | 9, _ => exact c7_9
  | 10, _ => exact c7_10
  | 11, _ => exact c7_11
  | 12, _ => exact c7_12
  | 13, _ => exact c7_13
  | n + 14, h => omega
theorem n8 : (rowCands (qOf s) (pfx (qOf s) 3 8) 3).length = 10 := by decide +kernel
theorem c8_0 : subOK RL s 8 0 ((T.getD 8 []).getD 0 []) = true := by decide +kernel
theorem c8_1 : subOK RL s 8 1 ((T.getD 8 []).getD 1 []) = true := by decide +kernel
theorem c8_2 : subOK RL s 8 2 ((T.getD 8 []).getD 2 []) = true := by decide +kernel
theorem c8_3 : subOK RL s 8 3 ((T.getD 8 []).getD 3 []) = true := by decide +kernel
theorem c8_4 : subOK RL s 8 4 ((T.getD 8 []).getD 4 []) = true := by decide +kernel
theorem c8_5 : subOK RL s 8 5 ((T.getD 8 []).getD 5 []) = true := by decide +kernel
theorem c8_6 : subOK RL s 8 6 ((T.getD 8 []).getD 6 []) = true := by decide +kernel
theorem c8_7 : subOK RL s 8 7 ((T.getD 8 []).getD 7 []) = true := by decide +kernel
theorem c8_8 : subOK RL s 8 8 ((T.getD 8 []).getD 8 []) = true := by decide +kernel
theorem c8_9 : subOK RL s 8 9 ((T.getD 8 []).getD 9 []) = true := by decide +kernel
theorem c8 : ChunkSpec RL s 8 (T.getD 8 []) := by
  refine Or.inr fun i hi => ?_
  rw [n8] at hi
  match i, hi with
  | 0, _ => exact c8_0
  | 1, _ => exact c8_1
  | 2, _ => exact c8_2
  | 3, _ => exact c8_3
  | 4, _ => exact c8_4
  | 5, _ => exact c8_5
  | 6, _ => exact c8_6
  | 7, _ => exact c8_7
  | 8, _ => exact c8_8
  | 9, _ => exact c8_9
  | n + 10, h => omega
theorem c9 : ChunkSpec RL s 9 (T.getD 9 []) := Or.inl (by decide +kernel)
theorem c10 : ChunkSpec RL s 10 (T.getD 10 []) := Or.inl (by decide +kernel)
theorem c11 : ChunkSpec RL s 11 (T.getD 11 []) := Or.inl (by decide +kernel)
theorem c12 : ChunkSpec RL s 12 (T.getD 12 []) := Or.inl (by decide +kernel)
theorem n13 : (rowCands (qOf s) (pfx (qOf s) 3 13) 3).length = 8 := by decide +kernel
theorem c13_0 : subOK RL s 13 0 ((T.getD 13 []).getD 0 []) = true := by decide +kernel
theorem c13_1 : subOK RL s 13 1 ((T.getD 13 []).getD 1 []) = true := by decide +kernel
theorem c13_2 : subOK RL s 13 2 ((T.getD 13 []).getD 2 []) = true := by decide +kernel
theorem c13_3 : subOK RL s 13 3 ((T.getD 13 []).getD 3 []) = true := by decide +kernel
theorem c13_4 : subOK RL s 13 4 ((T.getD 13 []).getD 4 []) = true := by decide +kernel
theorem c13_5 : subOK RL s 13 5 ((T.getD 13 []).getD 5 []) = true := by decide +kernel
theorem c13_6 : subOK RL s 13 6 ((T.getD 13 []).getD 6 []) = true := by decide +kernel
theorem c13_7 : subOK RL s 13 7 ((T.getD 13 []).getD 7 []) = true := by decide +kernel
theorem c13 : ChunkSpec RL s 13 (T.getD 13 []) := by
  refine Or.inr fun i hi => ?_
  rw [n13] at hi
  match i, hi with
  | 0, _ => exact c13_0
  | 1, _ => exact c13_1
  | 2, _ => exact c13_2
  | 3, _ => exact c13_3
  | 4, _ => exact c13_4
  | 5, _ => exact c13_5
  | 6, _ => exact c13_6
  | 7, _ => exact c13_7
  | n + 8, h => omega
theorem c14 : ChunkSpec RL s 14 (T.getD 14 []) := Or.inl (by decide +kernel)
theorem n15 : (rowCands (qOf s) (pfx (qOf s) 3 15) 3).length = 6 := by decide +kernel
theorem c15_0 : subOK RL s 15 0 ((T.getD 15 []).getD 0 []) = true := by decide +kernel
theorem c15_1 : subOK RL s 15 1 ((T.getD 15 []).getD 1 []) = true := by decide +kernel
theorem c15_2 : subOK RL s 15 2 ((T.getD 15 []).getD 2 []) = true := by decide +kernel
theorem c15_3 : subOK RL s 15 3 ((T.getD 15 []).getD 3 []) = true := by decide +kernel
theorem c15_4 : subOK RL s 15 4 ((T.getD 15 []).getD 4 []) = true := by decide +kernel
theorem c15_5 : subOK RL s 15 5 ((T.getD 15 []).getD 5 []) = true := by decide +kernel
theorem c15 : ChunkSpec RL s 15 (T.getD 15 []) := by
  refine Or.inr fun i hi => ?_
  rw [n15] at hi
  match i, hi with
  | 0, _ => exact c15_0
  | 1, _ => exact c15_1
  | 2, _ => exact c15_2
  | 3, _ => exact c15_3
  | 4, _ => exact c15_4
  | 5, _ => exact c15_5
  | n + 6, h => omega
theorem c16 : ChunkSpec RL s 16 (T.getD 16 []) := Or.inl (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T09
