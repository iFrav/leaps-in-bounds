module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD07

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T07

set_option maxRecDepth 100000

theorem c0 : ChunkSpec RL s 0 (T.getD 0 []) := Or.inl (by decide +kernel)
theorem c1 : ChunkSpec RL s 1 (T.getD 1 []) := Or.inl (by decide +kernel)
theorem c2 : ChunkSpec RL s 2 (T.getD 2 []) := Or.inl (by decide +kernel)
theorem c3 : ChunkSpec RL s 3 (T.getD 3 []) := Or.inl (by decide +kernel)
theorem c4 : ChunkSpec RL s 4 (T.getD 4 []) := Or.inl (by decide +kernel)
theorem n5 : (rowCands (qOf s) (pfx (qOf s) 3 5) 3).length = 11 := by decide +kernel
theorem c5_0 : subOK RL s 5 0 ((T.getD 5 []).getD 0 []) = true := by decide +kernel
theorem c5_1 : subOK RL s 5 1 ((T.getD 5 []).getD 1 []) = true := by decide +kernel
theorem c5_2 : subOK RL s 5 2 ((T.getD 5 []).getD 2 []) = true := by decide +kernel
theorem c5_3 : subOK RL s 5 3 ((T.getD 5 []).getD 3 []) = true := by decide +kernel
theorem c5_4 : subOK RL s 5 4 ((T.getD 5 []).getD 4 []) = true := by decide +kernel
theorem c5_5 : subOK RL s 5 5 ((T.getD 5 []).getD 5 []) = true := by decide +kernel
theorem c5_6 : subOK RL s 5 6 ((T.getD 5 []).getD 6 []) = true := by decide +kernel
theorem c5_7 : subOK RL s 5 7 ((T.getD 5 []).getD 7 []) = true := by decide +kernel
theorem c5_8 : subOK RL s 5 8 ((T.getD 5 []).getD 8 []) = true := by decide +kernel
theorem c5_9 : subOK RL s 5 9 ((T.getD 5 []).getD 9 []) = true := by decide +kernel
theorem c5_10 : subOK RL s 5 10 ((T.getD 5 []).getD 10 []) = true := by decide +kernel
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
  | 8, _ => exact c5_8
  | 9, _ => exact c5_9
  | 10, _ => exact c5_10
  | n + 11, h => omega
theorem c6 : ChunkSpec RL s 6 (T.getD 6 []) := Or.inl (by decide +kernel)
theorem c7 : ChunkSpec RL s 7 (T.getD 7 []) := Or.inl (by decide +kernel)
theorem c8 : ChunkSpec RL s 8 (T.getD 8 []) := Or.inl (by decide +kernel)
theorem c9 : ChunkSpec RL s 9 (T.getD 9 []) := Or.inl (by decide +kernel)
theorem n10 : (rowCands (qOf s) (pfx (qOf s) 3 10) 3).length = 11 := by decide +kernel
theorem c10_0 : subOK RL s 10 0 ((T.getD 10 []).getD 0 []) = true := by decide +kernel
theorem c10_1 : subOK RL s 10 1 ((T.getD 10 []).getD 1 []) = true := by decide +kernel
theorem c10_2 : subOK RL s 10 2 ((T.getD 10 []).getD 2 []) = true := by decide +kernel
theorem c10_3 : subOK RL s 10 3 ((T.getD 10 []).getD 3 []) = true := by decide +kernel
theorem c10_4 : subOK RL s 10 4 ((T.getD 10 []).getD 4 []) = true := by decide +kernel
theorem c10_5 : subOK RL s 10 5 ((T.getD 10 []).getD 5 []) = true := by decide +kernel
theorem c10_6 : subOK RL s 10 6 ((T.getD 10 []).getD 6 []) = true := by decide +kernel
theorem c10_7 : subOK RL s 10 7 ((T.getD 10 []).getD 7 []) = true := by decide +kernel
theorem c10_8 : subOK RL s 10 8 ((T.getD 10 []).getD 8 []) = true := by decide +kernel
theorem c10_9 : subOK RL s 10 9 ((T.getD 10 []).getD 9 []) = true := by decide +kernel
theorem c10_10 : subOK RL s 10 10 ((T.getD 10 []).getD 10 []) = true := by decide +kernel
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
  | 8, _ => exact c10_8
  | 9, _ => exact c10_9
  | 10, _ => exact c10_10
  | n + 11, h => omega
theorem c11 : ChunkSpec RL s 11 (T.getD 11 []) := Or.inl (by decide +kernel)
theorem c12 : ChunkSpec RL s 12 (T.getD 12 []) := Or.inl (by decide +kernel)
theorem c13 : ChunkSpec RL s 13 (T.getD 13 []) := Or.inl (by decide +kernel)
theorem c14 : ChunkSpec RL s 14 (T.getD 14 []) := Or.inl (by decide +kernel)
theorem c15 : ChunkSpec RL s 15 (T.getD 15 []) := Or.inl (by decide +kernel)
theorem c16 : ChunkSpec RL s 16 (T.getD 16 []) := Or.inl (by decide +kernel)
theorem n17 : (rowCands (qOf s) (pfx (qOf s) 3 17) 3).length = 15 := by decide +kernel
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
theorem c17_10 : subOK RL s 17 10 ((T.getD 17 []).getD 10 []) = true := by decide +kernel
theorem c17_11 : subOK RL s 17 11 ((T.getD 17 []).getD 11 []) = true := by decide +kernel
theorem c17_12 : subOK RL s 17 12 ((T.getD 17 []).getD 12 []) = true := by decide +kernel
theorem c17_13 : subOK RL s 17 13 ((T.getD 17 []).getD 13 []) = true := by decide +kernel
theorem c17_14 : subOK RL s 17 14 ((T.getD 17 []).getD 14 []) = true := by decide +kernel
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
  | 10, _ => exact c17_10
  | 11, _ => exact c17_11
  | 12, _ => exact c17_12
  | 13, _ => exact c17_13
  | 14, _ => exact c17_14
  | n + 15, h => omega
theorem c18 : ChunkSpec RL s 18 (T.getD 18 []) := Or.inl (by decide +kernel)
theorem c19 : ChunkSpec RL s 19 (T.getD 19 []) := Or.inl (by decide +kernel)
theorem c20 : ChunkSpec RL s 20 (T.getD 20 []) := Or.inl (by decide +kernel)
theorem n21 : (rowCands (qOf s) (pfx (qOf s) 3 21) 3).length = 11 := by decide +kernel
theorem c21_0 : subOK RL s 21 0 ((T.getD 21 []).getD 0 []) = true := by decide +kernel
theorem c21_1 : subOK RL s 21 1 ((T.getD 21 []).getD 1 []) = true := by decide +kernel
theorem c21_2 : subOK RL s 21 2 ((T.getD 21 []).getD 2 []) = true := by decide +kernel
theorem c21_3 : subOK RL s 21 3 ((T.getD 21 []).getD 3 []) = true := by decide +kernel
theorem c21_4 : subOK RL s 21 4 ((T.getD 21 []).getD 4 []) = true := by decide +kernel
theorem c21_5 : subOK RL s 21 5 ((T.getD 21 []).getD 5 []) = true := by decide +kernel
theorem c21_6 : subOK RL s 21 6 ((T.getD 21 []).getD 6 []) = true := by decide +kernel
theorem c21_7 : subOK RL s 21 7 ((T.getD 21 []).getD 7 []) = true := by decide +kernel
theorem c21_8 : subOK RL s 21 8 ((T.getD 21 []).getD 8 []) = true := by decide +kernel
theorem c21_9 : subOK RL s 21 9 ((T.getD 21 []).getD 9 []) = true := by decide +kernel
theorem c21_10 : subOK RL s 21 10 ((T.getD 21 []).getD 10 []) = true := by decide +kernel
theorem c21 : ChunkSpec RL s 21 (T.getD 21 []) := by
  refine Or.inr fun i hi => ?_
  rw [n21] at hi
  match i, hi with
  | 0, _ => exact c21_0
  | 1, _ => exact c21_1
  | 2, _ => exact c21_2
  | 3, _ => exact c21_3
  | 4, _ => exact c21_4
  | 5, _ => exact c21_5
  | 6, _ => exact c21_6
  | 7, _ => exact c21_7
  | 8, _ => exact c21_8
  | 9, _ => exact c21_9
  | 10, _ => exact c21_10
  | n + 11, h => omega
theorem n22 : (rowCands (qOf s) (pfx (qOf s) 3 22) 3).length = 11 := by decide +kernel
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
theorem c22_10 : subOK RL s 22 10 ((T.getD 22 []).getD 10 []) = true := by decide +kernel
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
  | 10, _ => exact c22_10
  | n + 11, h => omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T07
