module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD08

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T08

set_option maxRecDepth 100000

theorem c0 : ChunkSpec RL s 0 (T.getD 0 []) := Or.inl (by decide +kernel)
theorem c1 : ChunkSpec RL s 1 (T.getD 1 []) := Or.inl (by decide +kernel)
theorem c2 : ChunkSpec RL s 2 (T.getD 2 []) := Or.inl (by decide +kernel)
theorem n3 : (rowCands (qOf s) (pfx (qOf s) 3 3) 3).length = 11 := by decide +kernel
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
theorem c3_10 : subOK RL s 3 10 ((T.getD 3 []).getD 10 []) = true := by decide +kernel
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
  | 10, _ => exact c3_10
  | n + 11, h => omega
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
theorem n11 : (rowCands (qOf s) (pfx (qOf s) 3 11) 3).length = 15 := by decide +kernel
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
theorem c11_11 : subOK RL s 11 11 ((T.getD 11 []).getD 11 []) = true := by decide +kernel
theorem c11_12 : subOK RL s 11 12 ((T.getD 11 []).getD 12 []) = true := by decide +kernel
theorem c11_13 : subOK RL s 11 13 ((T.getD 11 []).getD 13 []) = true := by decide +kernel
theorem c11_14 : subOK RL s 11 14 ((T.getD 11 []).getD 14 []) = true := by decide +kernel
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
  | 11, _ => exact c11_11
  | 12, _ => exact c11_12
  | 13, _ => exact c11_13
  | 14, _ => exact c11_14
  | n + 15, h => omega
theorem n12 : (rowCands (qOf s) (pfx (qOf s) 3 12) 3).length = 8 := by decide +kernel
theorem c12_0 : subOK RL s 12 0 ((T.getD 12 []).getD 0 []) = true := by decide +kernel
theorem c12_1 : subOK RL s 12 1 ((T.getD 12 []).getD 1 []) = true := by decide +kernel
theorem c12_2 : subOK RL s 12 2 ((T.getD 12 []).getD 2 []) = true := by decide +kernel
theorem c12_3 : subOK RL s 12 3 ((T.getD 12 []).getD 3 []) = true := by decide +kernel
theorem c12_4 : subOK RL s 12 4 ((T.getD 12 []).getD 4 []) = true := by decide +kernel
theorem c12_5 : subOK RL s 12 5 ((T.getD 12 []).getD 5 []) = true := by decide +kernel
theorem c12_6 : subOK RL s 12 6 ((T.getD 12 []).getD 6 []) = true := by decide +kernel
theorem c12_7 : subOK RL s 12 7 ((T.getD 12 []).getD 7 []) = true := by decide +kernel
theorem c12 : ChunkSpec RL s 12 (T.getD 12 []) := by
  refine Or.inr fun i hi => ?_
  rw [n12] at hi
  match i, hi with
  | 0, _ => exact c12_0
  | 1, _ => exact c12_1
  | 2, _ => exact c12_2
  | 3, _ => exact c12_3
  | 4, _ => exact c12_4
  | 5, _ => exact c12_5
  | 6, _ => exact c12_6
  | 7, _ => exact c12_7
  | n + 8, h => omega
theorem c13 : ChunkSpec RL s 13 (T.getD 13 []) := Or.inl (by decide +kernel)
theorem c14 : ChunkSpec RL s 14 (T.getD 14 []) := Or.inl (by decide +kernel)
theorem n15 : (rowCands (qOf s) (pfx (qOf s) 3 15) 3).length = 11 := by decide +kernel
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
  | n + 11, h => omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T08
