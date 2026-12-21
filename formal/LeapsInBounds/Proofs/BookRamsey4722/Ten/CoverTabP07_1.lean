module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD07

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T07

set_option maxRecDepth 100000

theorem c23 : ChunkSpec RL s 23 (T.getD 23 []) := Or.inl (by decide +kernel)
theorem c24 : ChunkSpec RL s 24 (T.getD 24 []) := Or.inl (by decide +kernel)
theorem c25 : ChunkSpec RL s 25 (T.getD 25 []) := Or.inl (by decide +kernel)
theorem n26 : (rowCands (qOf s) (pfx (qOf s) 3 26) 3).length = 15 := by decide +kernel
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
theorem c26_11 : subOK RL s 26 11 ((T.getD 26 []).getD 11 []) = true := by decide +kernel
theorem c26_12 : subOK RL s 26 12 ((T.getD 26 []).getD 12 []) = true := by decide +kernel
theorem c26_13 : subOK RL s 26 13 ((T.getD 26 []).getD 13 []) = true := by decide +kernel
theorem c26_14 : subOK RL s 26 14 ((T.getD 26 []).getD 14 []) = true := by decide +kernel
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
  | 11, _ => exact c26_11
  | 12, _ => exact c26_12
  | 13, _ => exact c26_13
  | 14, _ => exact c26_14
  | n + 15, h => omega
theorem n27 : (rowCands (qOf s) (pfx (qOf s) 3 27) 3).length = 15 := by decide +kernel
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
theorem c27_11 : subOK RL s 27 11 ((T.getD 27 []).getD 11 []) = true := by decide +kernel
theorem c27_12 : subOK RL s 27 12 ((T.getD 27 []).getD 12 []) = true := by decide +kernel
theorem c27_13 : subOK RL s 27 13 ((T.getD 27 []).getD 13 []) = true := by decide +kernel
theorem c27_14 : subOK RL s 27 14 ((T.getD 27 []).getD 14 []) = true := by decide +kernel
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
  | 11, _ => exact c27_11
  | 12, _ => exact c27_12
  | 13, _ => exact c27_13
  | 14, _ => exact c27_14
  | n + 15, h => omega
theorem n28 : (rowCands (qOf s) (pfx (qOf s) 3 28) 3).length = 15 := by decide +kernel
theorem c28_0 : subOK RL s 28 0 ((T.getD 28 []).getD 0 []) = true := by decide +kernel
theorem c28_1 : subOK RL s 28 1 ((T.getD 28 []).getD 1 []) = true := by decide +kernel
theorem c28_2 : subOK RL s 28 2 ((T.getD 28 []).getD 2 []) = true := by decide +kernel
theorem c28_3 : subOK RL s 28 3 ((T.getD 28 []).getD 3 []) = true := by decide +kernel
theorem c28_4 : subOK RL s 28 4 ((T.getD 28 []).getD 4 []) = true := by decide +kernel
theorem c28_5 : subOK RL s 28 5 ((T.getD 28 []).getD 5 []) = true := by decide +kernel
theorem c28_6 : subOK RL s 28 6 ((T.getD 28 []).getD 6 []) = true := by decide +kernel
theorem c28_7 : subOK RL s 28 7 ((T.getD 28 []).getD 7 []) = true := by decide +kernel
theorem c28_8 : subOK RL s 28 8 ((T.getD 28 []).getD 8 []) = true := by decide +kernel
theorem c28_9 : subOK RL s 28 9 ((T.getD 28 []).getD 9 []) = true := by decide +kernel
theorem c28_10 : subOK RL s 28 10 ((T.getD 28 []).getD 10 []) = true := by decide +kernel
theorem c28_11 : subOK RL s 28 11 ((T.getD 28 []).getD 11 []) = true := by decide +kernel
theorem c28_12 : subOK RL s 28 12 ((T.getD 28 []).getD 12 []) = true := by decide +kernel
theorem c28_13 : subOK RL s 28 13 ((T.getD 28 []).getD 13 []) = true := by decide +kernel
theorem c28_14 : subOK RL s 28 14 ((T.getD 28 []).getD 14 []) = true := by decide +kernel
theorem c28 : ChunkSpec RL s 28 (T.getD 28 []) := by
  refine Or.inr fun i hi => ?_
  rw [n28] at hi
  match i, hi with
  | 0, _ => exact c28_0
  | 1, _ => exact c28_1
  | 2, _ => exact c28_2
  | 3, _ => exact c28_3
  | 4, _ => exact c28_4
  | 5, _ => exact c28_5
  | 6, _ => exact c28_6
  | 7, _ => exact c28_7
  | 8, _ => exact c28_8
  | 9, _ => exact c28_9
  | 10, _ => exact c28_10
  | 11, _ => exact c28_11
  | 12, _ => exact c28_12
  | 13, _ => exact c28_13
  | 14, _ => exact c28_14
  | n + 15, h => omega
theorem c29 : ChunkSpec RL s 29 (T.getD 29 []) := Or.inl (by decide +kernel)
theorem c30 : ChunkSpec RL s 30 (T.getD 30 []) := Or.inl (by decide +kernel)
theorem c31 : ChunkSpec RL s 31 (T.getD 31 []) := Or.inl (by decide +kernel)
theorem c32 : ChunkSpec RL s 32 (T.getD 32 []) := Or.inl (by decide +kernel)
theorem c33 : ChunkSpec RL s 33 (T.getD 33 []) := Or.inl (by decide +kernel)
theorem c34 : ChunkSpec RL s 34 (T.getD 34 []) := Or.inl (by decide +kernel)
theorem c35 : ChunkSpec RL s 35 (T.getD 35 []) := Or.inl (by decide +kernel)
theorem c36 : ChunkSpec RL s 36 (T.getD 36 []) := Or.inl (by decide +kernel)
theorem c37 : ChunkSpec RL s 37 (T.getD 37 []) := Or.inl (by decide +kernel)
theorem c38 : ChunkSpec RL s 38 (T.getD 38 []) := Or.inl (by decide +kernel)
theorem c39 : ChunkSpec RL s 39 (T.getD 39 []) := Or.inl (by decide +kernel)
theorem c40 : ChunkSpec RL s 40 (T.getD 40 []) := Or.inl (by decide +kernel)
theorem n41 : (rowCands (qOf s) (pfx (qOf s) 3 41) 3).length = 11 := by decide +kernel
theorem c41_0 : subOK RL s 41 0 ((T.getD 41 []).getD 0 []) = true := by decide +kernel
theorem c41_1 : subOK RL s 41 1 ((T.getD 41 []).getD 1 []) = true := by decide +kernel
theorem c41_2 : subOK RL s 41 2 ((T.getD 41 []).getD 2 []) = true := by decide +kernel
theorem c41_3 : subOK RL s 41 3 ((T.getD 41 []).getD 3 []) = true := by decide +kernel
theorem c41_4 : subOK RL s 41 4 ((T.getD 41 []).getD 4 []) = true := by decide +kernel
theorem c41_5 : subOK RL s 41 5 ((T.getD 41 []).getD 5 []) = true := by decide +kernel
theorem c41_6 : subOK RL s 41 6 ((T.getD 41 []).getD 6 []) = true := by decide +kernel
theorem c41_7 : subOK RL s 41 7 ((T.getD 41 []).getD 7 []) = true := by decide +kernel
theorem c41_8 : subOK RL s 41 8 ((T.getD 41 []).getD 8 []) = true := by decide +kernel
theorem c41_9 : subOK RL s 41 9 ((T.getD 41 []).getD 9 []) = true := by decide +kernel
theorem c41_10 : subOK RL s 41 10 ((T.getD 41 []).getD 10 []) = true := by decide +kernel
theorem c41 : ChunkSpec RL s 41 (T.getD 41 []) := by
  refine Or.inr fun i hi => ?_
  rw [n41] at hi
  match i, hi with
  | 0, _ => exact c41_0
  | 1, _ => exact c41_1
  | 2, _ => exact c41_2
  | 3, _ => exact c41_3
  | 4, _ => exact c41_4
  | 5, _ => exact c41_5
  | 6, _ => exact c41_6
  | 7, _ => exact c41_7
  | 8, _ => exact c41_8
  | 9, _ => exact c41_9
  | 10, _ => exact c41_10
  | n + 11, h => omega
theorem c42 : ChunkSpec RL s 42 (T.getD 42 []) := Or.inl (by decide +kernel)
theorem c43 : ChunkSpec RL s 43 (T.getD 43 []) := Or.inl (by decide +kernel)
theorem n44 : (rowCands (qOf s) (pfx (qOf s) 3 44) 3).length = 15 := by decide +kernel
theorem c44_0 : subOK RL s 44 0 ((T.getD 44 []).getD 0 []) = true := by decide +kernel
theorem c44_1 : subOK RL s 44 1 ((T.getD 44 []).getD 1 []) = true := by decide +kernel
theorem c44_2 : subOK RL s 44 2 ((T.getD 44 []).getD 2 []) = true := by decide +kernel
theorem c44_3 : subOK RL s 44 3 ((T.getD 44 []).getD 3 []) = true := by decide +kernel
theorem c44_4 : subOK RL s 44 4 ((T.getD 44 []).getD 4 []) = true := by decide +kernel
theorem c44_5 : subOK RL s 44 5 ((T.getD 44 []).getD 5 []) = true := by decide +kernel
theorem c44_6 : subOK RL s 44 6 ((T.getD 44 []).getD 6 []) = true := by decide +kernel
theorem c44_7 : subOK RL s 44 7 ((T.getD 44 []).getD 7 []) = true := by decide +kernel
theorem c44_8 : subOK RL s 44 8 ((T.getD 44 []).getD 8 []) = true := by decide +kernel
theorem c44_9 : subOK RL s 44 9 ((T.getD 44 []).getD 9 []) = true := by decide +kernel
theorem c44_10 : subOK RL s 44 10 ((T.getD 44 []).getD 10 []) = true := by decide +kernel
theorem c44_11 : subOK RL s 44 11 ((T.getD 44 []).getD 11 []) = true := by decide +kernel
theorem c44_12 : subOK RL s 44 12 ((T.getD 44 []).getD 12 []) = true := by decide +kernel
theorem c44_13 : subOK RL s 44 13 ((T.getD 44 []).getD 13 []) = true := by decide +kernel
theorem c44_14 : subOK RL s 44 14 ((T.getD 44 []).getD 14 []) = true := by decide +kernel
theorem c44 : ChunkSpec RL s 44 (T.getD 44 []) := by
  refine Or.inr fun i hi => ?_
  rw [n44] at hi
  match i, hi with
  | 0, _ => exact c44_0
  | 1, _ => exact c44_1
  | 2, _ => exact c44_2
  | 3, _ => exact c44_3
  | 4, _ => exact c44_4
  | 5, _ => exact c44_5
  | 6, _ => exact c44_6
  | 7, _ => exact c44_7
  | 8, _ => exact c44_8
  | 9, _ => exact c44_9
  | 10, _ => exact c44_10
  | 11, _ => exact c44_11
  | 12, _ => exact c44_12
  | 13, _ => exact c44_13
  | 14, _ => exact c44_14
  | n + 15, h => omega
theorem n45 : (rowCands (qOf s) (pfx (qOf s) 3 45) 3).length = 11 := by decide +kernel
theorem c45_0 : subOK RL s 45 0 ((T.getD 45 []).getD 0 []) = true := by decide +kernel
theorem c45_1 : subOK RL s 45 1 ((T.getD 45 []).getD 1 []) = true := by decide +kernel
theorem c45_2 : subOK RL s 45 2 ((T.getD 45 []).getD 2 []) = true := by decide +kernel
theorem c45_3 : subOK RL s 45 3 ((T.getD 45 []).getD 3 []) = true := by decide +kernel
theorem c45_4 : subOK RL s 45 4 ((T.getD 45 []).getD 4 []) = true := by decide +kernel
theorem c45_5 : subOK RL s 45 5 ((T.getD 45 []).getD 5 []) = true := by decide +kernel
theorem c45_6 : subOK RL s 45 6 ((T.getD 45 []).getD 6 []) = true := by decide +kernel
theorem c45_7 : subOK RL s 45 7 ((T.getD 45 []).getD 7 []) = true := by decide +kernel
theorem c45_8 : subOK RL s 45 8 ((T.getD 45 []).getD 8 []) = true := by decide +kernel
theorem c45_9 : subOK RL s 45 9 ((T.getD 45 []).getD 9 []) = true := by decide +kernel
theorem c45_10 : subOK RL s 45 10 ((T.getD 45 []).getD 10 []) = true := by decide +kernel
theorem c45 : ChunkSpec RL s 45 (T.getD 45 []) := by
  refine Or.inr fun i hi => ?_
  rw [n45] at hi
  match i, hi with
  | 0, _ => exact c45_0
  | 1, _ => exact c45_1
  | 2, _ => exact c45_2
  | 3, _ => exact c45_3
  | 4, _ => exact c45_4
  | 5, _ => exact c45_5
  | 6, _ => exact c45_6
  | 7, _ => exact c45_7
  | 8, _ => exact c45_8
  | 9, _ => exact c45_9
  | 10, _ => exact c45_10
  | n + 11, h => omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T07
