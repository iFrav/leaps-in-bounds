module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD14

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T14

set_option maxRecDepth 100000

theorem c0 : ChunkSpec RL s 0 (T.getD 0 []) := Or.inl (by decide +kernel)
theorem c1 : ChunkSpec RL s 1 (T.getD 1 []) := Or.inl (by decide +kernel)
theorem c2 : ChunkSpec RL s 2 (T.getD 2 []) := Or.inl (by decide +kernel)
theorem c3 : ChunkSpec RL s 3 (T.getD 3 []) := Or.inl (by decide +kernel)
theorem c4 : ChunkSpec RL s 4 (T.getD 4 []) := Or.inl (by decide +kernel)
theorem c5 : ChunkSpec RL s 5 (T.getD 5 []) := Or.inl (by decide +kernel)
theorem c6 : ChunkSpec RL s 6 (T.getD 6 []) := Or.inl (by decide +kernel)
theorem c7 : ChunkSpec RL s 7 (T.getD 7 []) := Or.inl (by decide +kernel)
theorem c8 : ChunkSpec RL s 8 (T.getD 8 []) := Or.inl (by decide +kernel)
theorem c9 : ChunkSpec RL s 9 (T.getD 9 []) := Or.inl (by decide +kernel)
theorem n10 : (rowCands (qOf s) (pfx (qOf s) 3 10) 3).length = 8 := by decide +kernel
theorem c10_0 : subOK RL s 10 0 ((T.getD 10 []).getD 0 []) = true := by decide +kernel
theorem c10_1 : subOK RL s 10 1 ((T.getD 10 []).getD 1 []) = true := by decide +kernel
theorem c10_2 : subOK RL s 10 2 ((T.getD 10 []).getD 2 []) = true := by decide +kernel
theorem c10_3 : subOK RL s 10 3 ((T.getD 10 []).getD 3 []) = true := by decide +kernel
theorem c10_4 : subOK RL s 10 4 ((T.getD 10 []).getD 4 []) = true := by decide +kernel
theorem c10_5 : subOK RL s 10 5 ((T.getD 10 []).getD 5 []) = true := by decide +kernel
theorem c10_6 : subOK RL s 10 6 ((T.getD 10 []).getD 6 []) = true := by decide +kernel
theorem c10_7 : subOK RL s 10 7 ((T.getD 10 []).getD 7 []) = true := by decide +kernel
theorem c10 : ChunkSpec RL s 10 (T.getD 10 []) := by
  refine Or.inr fun i hi => ?_
  rw [n10] at hi
  match i, hi with
  | 0, _ => exact c10_0
  | 1, _ => exact c10_1
  | 2, _ => exact c10_2
  | 3, _ => exact c10_3
  | 4, _ => exact c10_4
  | 5, _ => exact c10_5
  | 6, _ => exact c10_6
  | 7, _ => exact c10_7
  | n + 8, h => omega
theorem c11 : ChunkSpec RL s 11 (T.getD 11 []) := Or.inl (by decide +kernel)
theorem c12 : ChunkSpec RL s 12 (T.getD 12 []) := Or.inl (by decide +kernel)
theorem c13 : ChunkSpec RL s 13 (T.getD 13 []) := Or.inl (by decide +kernel)
theorem n14 : (rowCands (qOf s) (pfx (qOf s) 3 14) 3).length = 20 := by decide +kernel
theorem c14_0 : subOK RL s 14 0 ((T.getD 14 []).getD 0 []) = true := by decide +kernel
theorem c14_1 : subOK RL s 14 1 ((T.getD 14 []).getD 1 []) = true := by decide +kernel
theorem c14_2 : subOK RL s 14 2 ((T.getD 14 []).getD 2 []) = true := by decide +kernel
theorem c14_3 : subOK RL s 14 3 ((T.getD 14 []).getD 3 []) = true := by decide +kernel
theorem c14_4 : subOK RL s 14 4 ((T.getD 14 []).getD 4 []) = true := by decide +kernel
theorem c14_5 : subOK RL s 14 5 ((T.getD 14 []).getD 5 []) = true := by decide +kernel
theorem c14_6 : subOK RL s 14 6 ((T.getD 14 []).getD 6 []) = true := by decide +kernel
theorem c14_7 : subOK RL s 14 7 ((T.getD 14 []).getD 7 []) = true := by decide +kernel
theorem c14_8 : subOK RL s 14 8 ((T.getD 14 []).getD 8 []) = true := by decide +kernel
theorem c14_9 : subOK RL s 14 9 ((T.getD 14 []).getD 9 []) = true := by decide +kernel
theorem c14_10 : subOK RL s 14 10 ((T.getD 14 []).getD 10 []) = true := by decide +kernel
theorem c14_11 : subOK RL s 14 11 ((T.getD 14 []).getD 11 []) = true := by decide +kernel
theorem c14_12 : subOK RL s 14 12 ((T.getD 14 []).getD 12 []) = true := by decide +kernel
theorem c14_13 : subOK RL s 14 13 ((T.getD 14 []).getD 13 []) = true := by decide +kernel
theorem c14_14 : subOK RL s 14 14 ((T.getD 14 []).getD 14 []) = true := by decide +kernel
theorem c14_15 : subOK RL s 14 15 ((T.getD 14 []).getD 15 []) = true := by decide +kernel
theorem c14_16 : subOK RL s 14 16 ((T.getD 14 []).getD 16 []) = true := by decide +kernel
theorem c14_17 : subOK RL s 14 17 ((T.getD 14 []).getD 17 []) = true := by decide +kernel
theorem c14_18 : subOK RL s 14 18 ((T.getD 14 []).getD 18 []) = true := by decide +kernel
theorem c14_19 : subOK RL s 14 19 ((T.getD 14 []).getD 19 []) = true := by decide +kernel
theorem c14 : ChunkSpec RL s 14 (T.getD 14 []) := by
  refine Or.inr fun i hi => ?_
  rw [n14] at hi
  match i, hi with
  | 0, _ => exact c14_0
  | 1, _ => exact c14_1
  | 2, _ => exact c14_2
  | 3, _ => exact c14_3
  | 4, _ => exact c14_4
  | 5, _ => exact c14_5
  | 6, _ => exact c14_6
  | 7, _ => exact c14_7
  | 8, _ => exact c14_8
  | 9, _ => exact c14_9
  | 10, _ => exact c14_10
  | 11, _ => exact c14_11
  | 12, _ => exact c14_12
  | 13, _ => exact c14_13
  | 14, _ => exact c14_14
  | 15, _ => exact c14_15
  | 16, _ => exact c14_16
  | 17, _ => exact c14_17
  | 18, _ => exact c14_18
  | 19, _ => exact c14_19
  | n + 20, h => omega
theorem c15 : ChunkSpec RL s 15 (T.getD 15 []) := Or.inl (by decide +kernel)
theorem n16 : (rowCands (qOf s) (pfx (qOf s) 3 16) 3).length = 10 := by decide +kernel
theorem c16_0 : subOK RL s 16 0 ((T.getD 16 []).getD 0 []) = true := by decide +kernel
theorem c16_1 : subOK RL s 16 1 ((T.getD 16 []).getD 1 []) = true := by decide +kernel
theorem c16_2 : subOK RL s 16 2 ((T.getD 16 []).getD 2 []) = true := by decide +kernel
theorem c16_3 : subOK RL s 16 3 ((T.getD 16 []).getD 3 []) = true := by decide +kernel
theorem c16_4 : subOK RL s 16 4 ((T.getD 16 []).getD 4 []) = true := by decide +kernel
theorem c16_5 : subOK RL s 16 5 ((T.getD 16 []).getD 5 []) = true := by decide +kernel
theorem c16_6 : subOK RL s 16 6 ((T.getD 16 []).getD 6 []) = true := by decide +kernel
theorem c16_7 : subOK RL s 16 7 ((T.getD 16 []).getD 7 []) = true := by decide +kernel
theorem c16_8 : subOK RL s 16 8 ((T.getD 16 []).getD 8 []) = true := by decide +kernel
theorem c16_9 : subOK RL s 16 9 ((T.getD 16 []).getD 9 []) = true := by decide +kernel
theorem c16 : ChunkSpec RL s 16 (T.getD 16 []) := by
  refine Or.inr fun i hi => ?_
  rw [n16] at hi
  match i, hi with
  | 0, _ => exact c16_0
  | 1, _ => exact c16_1
  | 2, _ => exact c16_2
  | 3, _ => exact c16_3
  | 4, _ => exact c16_4
  | 5, _ => exact c16_5
  | 6, _ => exact c16_6
  | 7, _ => exact c16_7
  | 8, _ => exact c16_8
  | 9, _ => exact c16_9
  | n + 10, h => omega
theorem n17 : (rowCands (qOf s) (pfx (qOf s) 3 17) 3).length = 10 := by decide +kernel
theorem c17_0 : subOK RL s 17 0 ((T.getD 17 []).getD 0 []) = true := by decide +kernel
theorem c17_1 : subOK RL s 17 1 ((T.getD 17 []).getD 1 []) = true := by decide +kernel
theorem c17_2 : subOK RL s 17 2 ((T.getD 17 []).getD 2 []) = true := by decide +kernel
theorem c17_3 : subOK RL s 17 3 ((T.getD 17 []).getD 3 []) = true := by decide +kernel
theorem c17_4 : subOK RL s 17 4 ((T.getD 17 []).getD 4 []) = true := by decide +kernel
theorem c17_5 : subOK RL s 17 5 ((T.getD 17 []).getD 5 []) = true := by decide +kernel
theorem c17_6 : subOK RL s 17 6 ((T.getD 17 []).getD 6 []) = true := by decide +kernel
theorem c17_7 : subOK RL s 17 7 ((T.getD 17 []).getD 7 []) = true := by decide +kernel
theorem c17_8 : subOK RL s 17 8 ((T.getD 17 []).getD 8 []) = true := by decide +kernel
theorem c17_9 : subOK RL s 17 9 ((T.getD 17 []).getD 9 []) = true := by decide +kernel
theorem c17 : ChunkSpec RL s 17 (T.getD 17 []) := by
  refine Or.inr fun i hi => ?_
  rw [n17] at hi
  match i, hi with
  | 0, _ => exact c17_0
  | 1, _ => exact c17_1
  | 2, _ => exact c17_2
  | 3, _ => exact c17_3
  | 4, _ => exact c17_4
  | 5, _ => exact c17_5
  | 6, _ => exact c17_6
  | 7, _ => exact c17_7
  | 8, _ => exact c17_8
  | 9, _ => exact c17_9
  | n + 10, h => omega
theorem n18 : (rowCands (qOf s) (pfx (qOf s) 3 18) 3).length = 6 := by decide +kernel
theorem c18_0 : subOK RL s 18 0 ((T.getD 18 []).getD 0 []) = true := by decide +kernel
theorem c18_1 : subOK RL s 18 1 ((T.getD 18 []).getD 1 []) = true := by decide +kernel
theorem c18_2 : subOK RL s 18 2 ((T.getD 18 []).getD 2 []) = true := by decide +kernel
theorem c18_3 : subOK RL s 18 3 ((T.getD 18 []).getD 3 []) = true := by decide +kernel
theorem c18_4 : subOK RL s 18 4 ((T.getD 18 []).getD 4 []) = true := by decide +kernel
theorem c18_5 : subOK RL s 18 5 ((T.getD 18 []).getD 5 []) = true := by decide +kernel
theorem c18 : ChunkSpec RL s 18 (T.getD 18 []) := by
  refine Or.inr fun i hi => ?_
  rw [n18] at hi
  match i, hi with
  | 0, _ => exact c18_0
  | 1, _ => exact c18_1
  | 2, _ => exact c18_2
  | 3, _ => exact c18_3
  | 4, _ => exact c18_4
  | 5, _ => exact c18_5
  | n + 6, h => omega
theorem c19 : ChunkSpec RL s 19 (T.getD 19 []) := Or.inl (by decide +kernel)
theorem c20 : ChunkSpec RL s 20 (T.getD 20 []) := Or.inl (by decide +kernel)
theorem c21 : ChunkSpec RL s 21 (T.getD 21 []) := Or.inl (by decide +kernel)
theorem n22 : (rowCands (qOf s) (pfx (qOf s) 3 22) 3).length = 10 := by decide +kernel
theorem c22_0 : subOK RL s 22 0 ((T.getD 22 []).getD 0 []) = true := by decide +kernel
theorem c22_1 : subOK RL s 22 1 ((T.getD 22 []).getD 1 []) = true := by decide +kernel
theorem c22_2 : subOK RL s 22 2 ((T.getD 22 []).getD 2 []) = true := by decide +kernel
theorem c22_3 : subOK RL s 22 3 ((T.getD 22 []).getD 3 []) = true := by decide +kernel
theorem c22_4 : subOK RL s 22 4 ((T.getD 22 []).getD 4 []) = true := by decide +kernel
theorem c22_5 : subOK RL s 22 5 ((T.getD 22 []).getD 5 []) = true := by decide +kernel
theorem c22_6 : subOK RL s 22 6 ((T.getD 22 []).getD 6 []) = true := by decide +kernel
theorem c22_7 : subOK RL s 22 7 ((T.getD 22 []).getD 7 []) = true := by decide +kernel
theorem c22_8 : subOK RL s 22 8 ((T.getD 22 []).getD 8 []) = true := by decide +kernel
theorem c22_9 : subOK RL s 22 9 ((T.getD 22 []).getD 9 []) = true := by decide +kernel
theorem c22 : ChunkSpec RL s 22 (T.getD 22 []) := by
  refine Or.inr fun i hi => ?_
  rw [n22] at hi
  match i, hi with
  | 0, _ => exact c22_0
  | 1, _ => exact c22_1
  | 2, _ => exact c22_2
  | 3, _ => exact c22_3
  | 4, _ => exact c22_4
  | 5, _ => exact c22_5
  | 6, _ => exact c22_6
  | 7, _ => exact c22_7
  | 8, _ => exact c22_8
  | 9, _ => exact c22_9
  | n + 10, h => omega
theorem n23 : (rowCands (qOf s) (pfx (qOf s) 3 23) 3).length = 10 := by decide +kernel
theorem c23_0 : subOK RL s 23 0 ((T.getD 23 []).getD 0 []) = true := by decide +kernel
theorem c23_1 : subOK RL s 23 1 ((T.getD 23 []).getD 1 []) = true := by decide +kernel
theorem c23_2 : subOK RL s 23 2 ((T.getD 23 []).getD 2 []) = true := by decide +kernel
theorem c23_3 : subOK RL s 23 3 ((T.getD 23 []).getD 3 []) = true := by decide +kernel
theorem c23_4 : subOK RL s 23 4 ((T.getD 23 []).getD 4 []) = true := by decide +kernel
theorem c23_5 : subOK RL s 23 5 ((T.getD 23 []).getD 5 []) = true := by decide +kernel
theorem c23_6 : subOK RL s 23 6 ((T.getD 23 []).getD 6 []) = true := by decide +kernel
theorem c23_7 : subOK RL s 23 7 ((T.getD 23 []).getD 7 []) = true := by decide +kernel
theorem c23_8 : subOK RL s 23 8 ((T.getD 23 []).getD 8 []) = true := by decide +kernel
theorem c23_9 : subOK RL s 23 9 ((T.getD 23 []).getD 9 []) = true := by decide +kernel
theorem c23 : ChunkSpec RL s 23 (T.getD 23 []) := by
  refine Or.inr fun i hi => ?_
  rw [n23] at hi
  match i, hi with
  | 0, _ => exact c23_0
  | 1, _ => exact c23_1
  | 2, _ => exact c23_2
  | 3, _ => exact c23_3
  | 4, _ => exact c23_4
  | 5, _ => exact c23_5
  | 6, _ => exact c23_6
  | 7, _ => exact c23_7
  | 8, _ => exact c23_8
  | 9, _ => exact c23_9
  | n + 10, h => omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T14
