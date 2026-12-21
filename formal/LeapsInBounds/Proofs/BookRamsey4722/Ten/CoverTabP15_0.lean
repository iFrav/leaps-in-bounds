module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD15

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T15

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
theorem c10 : ChunkSpec RL s 10 (T.getD 10 []) := Or.inl (by decide +kernel)
theorem c11 : ChunkSpec RL s 11 (T.getD 11 []) := Or.inl (by decide +kernel)
theorem c12 : ChunkSpec RL s 12 (T.getD 12 []) := Or.inl (by decide +kernel)
theorem c13 : ChunkSpec RL s 13 (T.getD 13 []) := Or.inl (by decide +kernel)
theorem c14 : ChunkSpec RL s 14 (T.getD 14 []) := Or.inl (by decide +kernel)
theorem c15 : ChunkSpec RL s 15 (T.getD 15 []) := Or.inl (by decide +kernel)
theorem c16 : ChunkSpec RL s 16 (T.getD 16 []) := Or.inl (by decide +kernel)
theorem c17 : ChunkSpec RL s 17 (T.getD 17 []) := Or.inl (by decide +kernel)
theorem c18 : ChunkSpec RL s 18 (T.getD 18 []) := Or.inl (by decide +kernel)
theorem c19 : ChunkSpec RL s 19 (T.getD 19 []) := Or.inl (by decide +kernel)
theorem c20 : ChunkSpec RL s 20 (T.getD 20 []) := Or.inl (by decide +kernel)
theorem c21 : ChunkSpec RL s 21 (T.getD 21 []) := Or.inl (by decide +kernel)
theorem c22 : ChunkSpec RL s 22 (T.getD 22 []) := Or.inl (by decide +kernel)
theorem n23 : (rowCands (qOf s) (pfx (qOf s) 3 23) 3).length = 20 := by decide +kernel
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
theorem c23_10 : subOK RL s 23 10 ((T.getD 23 []).getD 10 []) = true := by decide +kernel
theorem c23_11 : subOK RL s 23 11 ((T.getD 23 []).getD 11 []) = true := by decide +kernel
theorem c23_12 : subOK RL s 23 12 ((T.getD 23 []).getD 12 []) = true := by decide +kernel
theorem c23_13 : subOK RL s 23 13 ((T.getD 23 []).getD 13 []) = true := by decide +kernel
theorem c23_14 : subOK RL s 23 14 ((T.getD 23 []).getD 14 []) = true := by decide +kernel
theorem c23_15 : subOK RL s 23 15 ((T.getD 23 []).getD 15 []) = true := by decide +kernel
theorem c23_16 : subOK RL s 23 16 ((T.getD 23 []).getD 16 []) = true := by decide +kernel
theorem c23_17 : subOK RL s 23 17 ((T.getD 23 []).getD 17 []) = true := by decide +kernel
theorem c23_18 : subOK RL s 23 18 ((T.getD 23 []).getD 18 []) = true := by decide +kernel
theorem c23_19 : subOK RL s 23 19 ((T.getD 23 []).getD 19 []) = true := by decide +kernel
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
  | 10, _ => exact c23_10
  | 11, _ => exact c23_11
  | 12, _ => exact c23_12
  | 13, _ => exact c23_13
  | 14, _ => exact c23_14
  | 15, _ => exact c23_15
  | 16, _ => exact c23_16
  | 17, _ => exact c23_17
  | 18, _ => exact c23_18
  | 19, _ => exact c23_19
  | n + 20, h => omega
theorem c24 : ChunkSpec RL s 24 (T.getD 24 []) := Or.inl (by decide +kernel)
theorem c25 : ChunkSpec RL s 25 (T.getD 25 []) := Or.inl (by decide +kernel)
theorem n26 : (rowCands (qOf s) (pfx (qOf s) 3 26) 3).length = 11 := by decide +kernel
theorem c26_0 : subOK RL s 26 0 ((T.getD 26 []).getD 0 []) = true := by decide +kernel
theorem c26_1 : subOK RL s 26 1 ((T.getD 26 []).getD 1 []) = true := by decide +kernel
theorem c26_2 : subOK RL s 26 2 ((T.getD 26 []).getD 2 []) = true := by decide +kernel
theorem c26_3 : subOK RL s 26 3 ((T.getD 26 []).getD 3 []) = true := by decide +kernel
theorem c26_4 : subOK RL s 26 4 ((T.getD 26 []).getD 4 []) = true := by decide +kernel
theorem c26_5 : subOK RL s 26 5 ((T.getD 26 []).getD 5 []) = true := by decide +kernel
theorem c26_6 : subOK RL s 26 6 ((T.getD 26 []).getD 6 []) = true := by decide +kernel
theorem c26_7 : subOK RL s 26 7 ((T.getD 26 []).getD 7 []) = true := by decide +kernel
theorem c26_8 : subOK RL s 26 8 ((T.getD 26 []).getD 8 []) = true := by decide +kernel
theorem c26_9 : subOK RL s 26 9 ((T.getD 26 []).getD 9 []) = true := by decide +kernel
theorem c26_10 : subOK RL s 26 10 ((T.getD 26 []).getD 10 []) = true := by decide +kernel
theorem c26 : ChunkSpec RL s 26 (T.getD 26 []) := by
  refine Or.inr fun i hi => ?_
  rw [n26] at hi
  match i, hi with
  | 0, _ => exact c26_0
  | 1, _ => exact c26_1
  | 2, _ => exact c26_2
  | 3, _ => exact c26_3
  | 4, _ => exact c26_4
  | 5, _ => exact c26_5
  | 6, _ => exact c26_6
  | 7, _ => exact c26_7
  | 8, _ => exact c26_8
  | 9, _ => exact c26_9
  | 10, _ => exact c26_10
  | n + 11, h => omega
theorem n27 : (rowCands (qOf s) (pfx (qOf s) 3 27) 3).length = 11 := by decide +kernel
theorem c27_0 : subOK RL s 27 0 ((T.getD 27 []).getD 0 []) = true := by decide +kernel
theorem c27_1 : subOK RL s 27 1 ((T.getD 27 []).getD 1 []) = true := by decide +kernel
theorem c27_2 : subOK RL s 27 2 ((T.getD 27 []).getD 2 []) = true := by decide +kernel
theorem c27_3 : subOK RL s 27 3 ((T.getD 27 []).getD 3 []) = true := by decide +kernel
theorem c27_4 : subOK RL s 27 4 ((T.getD 27 []).getD 4 []) = true := by decide +kernel
theorem c27_5 : subOK RL s 27 5 ((T.getD 27 []).getD 5 []) = true := by decide +kernel
theorem c27_6 : subOK RL s 27 6 ((T.getD 27 []).getD 6 []) = true := by decide +kernel
theorem c27_7 : subOK RL s 27 7 ((T.getD 27 []).getD 7 []) = true := by decide +kernel
theorem c27_8 : subOK RL s 27 8 ((T.getD 27 []).getD 8 []) = true := by decide +kernel
theorem c27_9 : subOK RL s 27 9 ((T.getD 27 []).getD 9 []) = true := by decide +kernel
theorem c27_10 : subOK RL s 27 10 ((T.getD 27 []).getD 10 []) = true := by decide +kernel
theorem c27 : ChunkSpec RL s 27 (T.getD 27 []) := by
  refine Or.inr fun i hi => ?_
  rw [n27] at hi
  match i, hi with
  | 0, _ => exact c27_0
  | 1, _ => exact c27_1
  | 2, _ => exact c27_2
  | 3, _ => exact c27_3
  | 4, _ => exact c27_4
  | 5, _ => exact c27_5
  | 6, _ => exact c27_6
  | 7, _ => exact c27_7
  | 8, _ => exact c27_8
  | 9, _ => exact c27_9
  | 10, _ => exact c27_10
  | n + 11, h => omega
theorem c28 : ChunkSpec RL s 28 (T.getD 28 []) := Or.inl (by decide +kernel)
theorem c29 : ChunkSpec RL s 29 (T.getD 29 []) := Or.inl (by decide +kernel)
theorem c30 : ChunkSpec RL s 30 (T.getD 30 []) := Or.inl (by decide +kernel)
theorem c31 : ChunkSpec RL s 31 (T.getD 31 []) := Or.inl (by decide +kernel)
theorem c32 : ChunkSpec RL s 32 (T.getD 32 []) := Or.inl (by decide +kernel)
theorem c33 : ChunkSpec RL s 33 (T.getD 33 []) := Or.inl (by decide +kernel)
theorem c34 : ChunkSpec RL s 34 (T.getD 34 []) := Or.inl (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T15
