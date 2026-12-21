module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD12

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T12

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
theorem n11 : (rowCands (qOf s) (pfx (qOf s) 3 11) 3).length = 11 := by decide +kernel
theorem c11_0 : subOK RL s 11 0 ((T.getD 11 []).getD 0 []) = true := by decide +kernel
theorem c11_1 : subOK RL s 11 1 ((T.getD 11 []).getD 1 []) = true := by decide +kernel
theorem c11_2 : subOK RL s 11 2 ((T.getD 11 []).getD 2 []) = true := by decide +kernel
theorem c11_3 : subOK RL s 11 3 ((T.getD 11 []).getD 3 []) = true := by decide +kernel
theorem c11_4 : subOK RL s 11 4 ((T.getD 11 []).getD 4 []) = true := by decide +kernel
theorem c11_5 : subOK RL s 11 5 ((T.getD 11 []).getD 5 []) = true := by decide +kernel
theorem c11_6 : subOK RL s 11 6 ((T.getD 11 []).getD 6 []) = true := by decide +kernel
theorem c11_7 : subOK RL s 11 7 ((T.getD 11 []).getD 7 []) = true := by decide +kernel
theorem c11_8 : subOK RL s 11 8 ((T.getD 11 []).getD 8 []) = true := by decide +kernel
theorem c11_9 : subOK RL s 11 9 ((T.getD 11 []).getD 9 []) = true := by decide +kernel
theorem c11_10 : subOK RL s 11 10 ((T.getD 11 []).getD 10 []) = true := by decide +kernel
theorem c11 : ChunkSpec RL s 11 (T.getD 11 []) := by
  refine Or.inr fun i hi => ?_
  rw [n11] at hi
  match i, hi with
  | 0, _ => exact c11_0
  | 1, _ => exact c11_1
  | 2, _ => exact c11_2
  | 3, _ => exact c11_3
  | 4, _ => exact c11_4
  | 5, _ => exact c11_5
  | 6, _ => exact c11_6
  | 7, _ => exact c11_7
  | 8, _ => exact c11_8
  | 9, _ => exact c11_9
  | 10, _ => exact c11_10
  | n + 11, h => omega
theorem c12 : ChunkSpec RL s 12 (T.getD 12 []) := Or.inl (by decide +kernel)
theorem n13 : (rowCands (qOf s) (pfx (qOf s) 3 13) 3).length = 15 := by decide +kernel
theorem c13_0 : subOK RL s 13 0 ((T.getD 13 []).getD 0 []) = true := by decide +kernel
theorem c13_1 : subOK RL s 13 1 ((T.getD 13 []).getD 1 []) = true := by decide +kernel
theorem c13_2 : subOK RL s 13 2 ((T.getD 13 []).getD 2 []) = true := by decide +kernel
theorem c13_3 : subOK RL s 13 3 ((T.getD 13 []).getD 3 []) = true := by decide +kernel
theorem c13_4 : subOK RL s 13 4 ((T.getD 13 []).getD 4 []) = true := by decide +kernel
theorem c13_5 : subOK RL s 13 5 ((T.getD 13 []).getD 5 []) = true := by decide +kernel
theorem c13_6 : subOK RL s 13 6 ((T.getD 13 []).getD 6 []) = true := by decide +kernel
theorem c13_7 : subOK RL s 13 7 ((T.getD 13 []).getD 7 []) = true := by decide +kernel
theorem c13_8 : subOK RL s 13 8 ((T.getD 13 []).getD 8 []) = true := by decide +kernel
theorem c13_9 : subOK RL s 13 9 ((T.getD 13 []).getD 9 []) = true := by decide +kernel
theorem c13_10 : subOK RL s 13 10 ((T.getD 13 []).getD 10 []) = true := by decide +kernel
theorem c13_11 : subOK RL s 13 11 ((T.getD 13 []).getD 11 []) = true := by decide +kernel
theorem c13_12 : subOK RL s 13 12 ((T.getD 13 []).getD 12 []) = true := by decide +kernel
theorem c13_13 : subOK RL s 13 13 ((T.getD 13 []).getD 13 []) = true := by decide +kernel
theorem c13_14 : subOK RL s 13 14 ((T.getD 13 []).getD 14 []) = true := by decide +kernel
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
  | 8, _ => exact c13_8
  | 9, _ => exact c13_9
  | 10, _ => exact c13_10
  | 11, _ => exact c13_11
  | 12, _ => exact c13_12
  | 13, _ => exact c13_13
  | 14, _ => exact c13_14
  | n + 15, h => omega
theorem n14 : (rowCands (qOf s) (pfx (qOf s) 3 14) 3).length = 15 := by decide +kernel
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
  | n + 15, h => omega
theorem n15 : (rowCands (qOf s) (pfx (qOf s) 3 15) 3).length = 15 := by decide +kernel
theorem c15_0 : subOK RL s 15 0 ((T.getD 15 []).getD 0 []) = true := by decide +kernel
theorem c15_1 : subOK RL s 15 1 ((T.getD 15 []).getD 1 []) = true := by decide +kernel
theorem c15_2 : subOK RL s 15 2 ((T.getD 15 []).getD 2 []) = true := by decide +kernel
theorem c15_3 : subOK RL s 15 3 ((T.getD 15 []).getD 3 []) = true := by decide +kernel
theorem c15_4 : subOK RL s 15 4 ((T.getD 15 []).getD 4 []) = true := by decide +kernel
theorem c15_5 : subOK RL s 15 5 ((T.getD 15 []).getD 5 []) = true := by decide +kernel
theorem c15_6 : subOK RL s 15 6 ((T.getD 15 []).getD 6 []) = true := by decide +kernel
theorem c15_7 : subOK RL s 15 7 ((T.getD 15 []).getD 7 []) = true := by decide +kernel
theorem c15_8 : subOK RL s 15 8 ((T.getD 15 []).getD 8 []) = true := by decide +kernel
theorem c15_9 : subOK RL s 15 9 ((T.getD 15 []).getD 9 []) = true := by decide +kernel
theorem c15_10 : subOK RL s 15 10 ((T.getD 15 []).getD 10 []) = true := by decide +kernel
theorem c15_11 : subOK RL s 15 11 ((T.getD 15 []).getD 11 []) = true := by decide +kernel
theorem c15_12 : subOK RL s 15 12 ((T.getD 15 []).getD 12 []) = true := by decide +kernel
theorem c15_13 : subOK RL s 15 13 ((T.getD 15 []).getD 13 []) = true := by decide +kernel
theorem c15_14 : subOK RL s 15 14 ((T.getD 15 []).getD 14 []) = true := by decide +kernel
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
  | 6, _ => exact c15_6
  | 7, _ => exact c15_7
  | 8, _ => exact c15_8
  | 9, _ => exact c15_9
  | 10, _ => exact c15_10
  | 11, _ => exact c15_11
  | 12, _ => exact c15_12
  | 13, _ => exact c15_13
  | 14, _ => exact c15_14
  | n + 15, h => omega
theorem c16 : ChunkSpec RL s 16 (T.getD 16 []) := Or.inl (by decide +kernel)
theorem c17 : ChunkSpec RL s 17 (T.getD 17 []) := Or.inl (by decide +kernel)
theorem n18 : (rowCands (qOf s) (pfx (qOf s) 3 18) 3).length = 11 := by decide +kernel
theorem c18_0 : subOK RL s 18 0 ((T.getD 18 []).getD 0 []) = true := by decide +kernel
theorem c18_1 : subOK RL s 18 1 ((T.getD 18 []).getD 1 []) = true := by decide +kernel
theorem c18_2 : subOK RL s 18 2 ((T.getD 18 []).getD 2 []) = true := by decide +kernel
theorem c18_3 : subOK RL s 18 3 ((T.getD 18 []).getD 3 []) = true := by decide +kernel
theorem c18_4 : subOK RL s 18 4 ((T.getD 18 []).getD 4 []) = true := by decide +kernel
theorem c18_5 : subOK RL s 18 5 ((T.getD 18 []).getD 5 []) = true := by decide +kernel
theorem c18_6 : subOK RL s 18 6 ((T.getD 18 []).getD 6 []) = true := by decide +kernel
theorem c18_7 : subOK RL s 18 7 ((T.getD 18 []).getD 7 []) = true := by decide +kernel
theorem c18_8 : subOK RL s 18 8 ((T.getD 18 []).getD 8 []) = true := by decide +kernel
theorem c18_9 : subOK RL s 18 9 ((T.getD 18 []).getD 9 []) = true := by decide +kernel
theorem c18_10 : subOK RL s 18 10 ((T.getD 18 []).getD 10 []) = true := by decide +kernel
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
  | 6, _ => exact c18_6
  | 7, _ => exact c18_7
  | 8, _ => exact c18_8
  | 9, _ => exact c18_9
  | 10, _ => exact c18_10
  | n + 11, h => omega
theorem c19 : ChunkSpec RL s 19 (T.getD 19 []) := Or.inl (by decide +kernel)
theorem n20 : (rowCands (qOf s) (pfx (qOf s) 3 20) 3).length = 11 := by decide +kernel
theorem c20_0 : subOK RL s 20 0 ((T.getD 20 []).getD 0 []) = true := by decide +kernel
theorem c20_1 : subOK RL s 20 1 ((T.getD 20 []).getD 1 []) = true := by decide +kernel
theorem c20_2 : subOK RL s 20 2 ((T.getD 20 []).getD 2 []) = true := by decide +kernel
theorem c20_3 : subOK RL s 20 3 ((T.getD 20 []).getD 3 []) = true := by decide +kernel
theorem c20_4 : subOK RL s 20 4 ((T.getD 20 []).getD 4 []) = true := by decide +kernel
theorem c20_5 : subOK RL s 20 5 ((T.getD 20 []).getD 5 []) = true := by decide +kernel
theorem c20_6 : subOK RL s 20 6 ((T.getD 20 []).getD 6 []) = true := by decide +kernel
theorem c20_7 : subOK RL s 20 7 ((T.getD 20 []).getD 7 []) = true := by decide +kernel
theorem c20_8 : subOK RL s 20 8 ((T.getD 20 []).getD 8 []) = true := by decide +kernel
theorem c20_9 : subOK RL s 20 9 ((T.getD 20 []).getD 9 []) = true := by decide +kernel
theorem c20_10 : subOK RL s 20 10 ((T.getD 20 []).getD 10 []) = true := by decide +kernel
theorem c20 : ChunkSpec RL s 20 (T.getD 20 []) := by
  refine Or.inr fun i hi => ?_
  rw [n20] at hi
  match i, hi with
  | 0, _ => exact c20_0
  | 1, _ => exact c20_1
  | 2, _ => exact c20_2
  | 3, _ => exact c20_3
  | 4, _ => exact c20_4
  | 5, _ => exact c20_5
  | 6, _ => exact c20_6
  | 7, _ => exact c20_7
  | 8, _ => exact c20_8
  | 9, _ => exact c20_9
  | 10, _ => exact c20_10
  | n + 11, h => omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T12
