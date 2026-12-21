module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD12

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T12

set_option maxRecDepth 100000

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
theorem c22 : ChunkSpec RL s 22 (T.getD 22 []) := Or.inl (by decide +kernel)
theorem c23 : ChunkSpec RL s 23 (T.getD 23 []) := Or.inl (by decide +kernel)
theorem c24 : ChunkSpec RL s 24 (T.getD 24 []) := Or.inl (by decide +kernel)
theorem n25 : (rowCands (qOf s) (pfx (qOf s) 3 25) 3).length = 15 := by decide +kernel
theorem c25_0 : subOK RL s 25 0 ((T.getD 25 []).getD 0 []) = true := by decide +kernel
theorem c25_1 : subOK RL s 25 1 ((T.getD 25 []).getD 1 []) = true := by decide +kernel
theorem c25_2 : subOK RL s 25 2 ((T.getD 25 []).getD 2 []) = true := by decide +kernel
theorem c25_3 : subOK RL s 25 3 ((T.getD 25 []).getD 3 []) = true := by decide +kernel
theorem c25_4 : subOK RL s 25 4 ((T.getD 25 []).getD 4 []) = true := by decide +kernel
theorem c25_5 : subOK RL s 25 5 ((T.getD 25 []).getD 5 []) = true := by decide +kernel
theorem c25_6 : subOK RL s 25 6 ((T.getD 25 []).getD 6 []) = true := by decide +kernel
theorem c25_7 : subOK RL s 25 7 ((T.getD 25 []).getD 7 []) = true := by decide +kernel
theorem c25_8 : subOK RL s 25 8 ((T.getD 25 []).getD 8 []) = true := by decide +kernel
theorem c25_9 : subOK RL s 25 9 ((T.getD 25 []).getD 9 []) = true := by decide +kernel
theorem c25_10 : subOK RL s 25 10 ((T.getD 25 []).getD 10 []) = true := by decide +kernel
theorem c25_11 : subOK RL s 25 11 ((T.getD 25 []).getD 11 []) = true := by decide +kernel
theorem c25_12 : subOK RL s 25 12 ((T.getD 25 []).getD 12 []) = true := by decide +kernel
theorem c25_13 : subOK RL s 25 13 ((T.getD 25 []).getD 13 []) = true := by decide +kernel
theorem c25_14 : subOK RL s 25 14 ((T.getD 25 []).getD 14 []) = true := by decide +kernel
theorem c25 : ChunkSpec RL s 25 (T.getD 25 []) := by
  refine Or.inr fun i hi => ?_
  rw [n25] at hi
  match i, hi with
  | 0, _ => exact c25_0
  | 1, _ => exact c25_1
  | 2, _ => exact c25_2
  | 3, _ => exact c25_3
  | 4, _ => exact c25_4
  | 5, _ => exact c25_5
  | 6, _ => exact c25_6
  | 7, _ => exact c25_7
  | 8, _ => exact c25_8
  | 9, _ => exact c25_9
  | 10, _ => exact c25_10
  | 11, _ => exact c25_11
  | 12, _ => exact c25_12
  | 13, _ => exact c25_13
  | 14, _ => exact c25_14
  | n + 15, h => omega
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
theorem c27 : ChunkSpec RL s 27 (T.getD 27 []) := Or.inl (by decide +kernel)
theorem c28 : ChunkSpec RL s 28 (T.getD 28 []) := Or.inl (by decide +kernel)
theorem c29 : ChunkSpec RL s 29 (T.getD 29 []) := Or.inl (by decide +kernel)
theorem c30 : ChunkSpec RL s 30 (T.getD 30 []) := Or.inl (by decide +kernel)
theorem c31 : ChunkSpec RL s 31 (T.getD 31 []) := Or.inl (by decide +kernel)
theorem n32 : (rowCands (qOf s) (pfx (qOf s) 3 32) 3).length = 15 := by decide +kernel
theorem c32_0 : subOK RL s 32 0 ((T.getD 32 []).getD 0 []) = true := by decide +kernel
theorem c32_1 : subOK RL s 32 1 ((T.getD 32 []).getD 1 []) = true := by decide +kernel
theorem c32_2 : subOK RL s 32 2 ((T.getD 32 []).getD 2 []) = true := by decide +kernel
theorem c32_3 : subOK RL s 32 3 ((T.getD 32 []).getD 3 []) = true := by decide +kernel
theorem c32_4 : subOK RL s 32 4 ((T.getD 32 []).getD 4 []) = true := by decide +kernel
theorem c32_5 : subOK RL s 32 5 ((T.getD 32 []).getD 5 []) = true := by decide +kernel
theorem c32_6 : subOK RL s 32 6 ((T.getD 32 []).getD 6 []) = true := by decide +kernel
theorem c32_7 : subOK RL s 32 7 ((T.getD 32 []).getD 7 []) = true := by decide +kernel
theorem c32_8 : subOK RL s 32 8 ((T.getD 32 []).getD 8 []) = true := by decide +kernel
theorem c32_9 : subOK RL s 32 9 ((T.getD 32 []).getD 9 []) = true := by decide +kernel
theorem c32_10 : subOK RL s 32 10 ((T.getD 32 []).getD 10 []) = true := by decide +kernel
theorem c32_11 : subOK RL s 32 11 ((T.getD 32 []).getD 11 []) = true := by decide +kernel
theorem c32_12 : subOK RL s 32 12 ((T.getD 32 []).getD 12 []) = true := by decide +kernel
theorem c32_13 : subOK RL s 32 13 ((T.getD 32 []).getD 13 []) = true := by decide +kernel
theorem c32_14 : subOK RL s 32 14 ((T.getD 32 []).getD 14 []) = true := by decide +kernel
theorem c32 : ChunkSpec RL s 32 (T.getD 32 []) := by
  refine Or.inr fun i hi => ?_
  rw [n32] at hi
  match i, hi with
  | 0, _ => exact c32_0
  | 1, _ => exact c32_1
  | 2, _ => exact c32_2
  | 3, _ => exact c32_3
  | 4, _ => exact c32_4
  | 5, _ => exact c32_5
  | 6, _ => exact c32_6
  | 7, _ => exact c32_7
  | 8, _ => exact c32_8
  | 9, _ => exact c32_9
  | 10, _ => exact c32_10
  | 11, _ => exact c32_11
  | 12, _ => exact c32_12
  | 13, _ => exact c32_13
  | 14, _ => exact c32_14
  | n + 15, h => omega
theorem c33 : ChunkSpec RL s 33 (T.getD 33 []) := Or.inl (by decide +kernel)
theorem c34 : ChunkSpec RL s 34 (T.getD 34 []) := Or.inl (by decide +kernel)
theorem c35 : ChunkSpec RL s 35 (T.getD 35 []) := Or.inl (by decide +kernel)
theorem n36 : (rowCands (qOf s) (pfx (qOf s) 3 36) 3).length = 15 := by decide +kernel
theorem c36_0 : subOK RL s 36 0 ((T.getD 36 []).getD 0 []) = true := by decide +kernel
theorem c36_1 : subOK RL s 36 1 ((T.getD 36 []).getD 1 []) = true := by decide +kernel
theorem c36_2 : subOK RL s 36 2 ((T.getD 36 []).getD 2 []) = true := by decide +kernel
theorem c36_3 : subOK RL s 36 3 ((T.getD 36 []).getD 3 []) = true := by decide +kernel
theorem c36_4 : subOK RL s 36 4 ((T.getD 36 []).getD 4 []) = true := by decide +kernel
theorem c36_5 : subOK RL s 36 5 ((T.getD 36 []).getD 5 []) = true := by decide +kernel
theorem c36_6 : subOK RL s 36 6 ((T.getD 36 []).getD 6 []) = true := by decide +kernel
theorem c36_7 : subOK RL s 36 7 ((T.getD 36 []).getD 7 []) = true := by decide +kernel
theorem c36_8 : subOK RL s 36 8 ((T.getD 36 []).getD 8 []) = true := by decide +kernel
theorem c36_9 : subOK RL s 36 9 ((T.getD 36 []).getD 9 []) = true := by decide +kernel
theorem c36_10 : subOK RL s 36 10 ((T.getD 36 []).getD 10 []) = true := by decide +kernel
theorem c36_11 : subOK RL s 36 11 ((T.getD 36 []).getD 11 []) = true := by decide +kernel
theorem c36_12 : subOK RL s 36 12 ((T.getD 36 []).getD 12 []) = true := by decide +kernel
theorem c36_13 : subOK RL s 36 13 ((T.getD 36 []).getD 13 []) = true := by decide +kernel
theorem c36_14 : subOK RL s 36 14 ((T.getD 36 []).getD 14 []) = true := by decide +kernel
theorem c36 : ChunkSpec RL s 36 (T.getD 36 []) := by
  refine Or.inr fun i hi => ?_
  rw [n36] at hi
  match i, hi with
  | 0, _ => exact c36_0
  | 1, _ => exact c36_1
  | 2, _ => exact c36_2
  | 3, _ => exact c36_3
  | 4, _ => exact c36_4
  | 5, _ => exact c36_5
  | 6, _ => exact c36_6
  | 7, _ => exact c36_7
  | 8, _ => exact c36_8
  | 9, _ => exact c36_9
  | 10, _ => exact c36_10
  | 11, _ => exact c36_11
  | 12, _ => exact c36_12
  | 13, _ => exact c36_13
  | 14, _ => exact c36_14
  | n + 15, h => omega
theorem n37 : (rowCands (qOf s) (pfx (qOf s) 3 37) 3).length = 15 := by decide +kernel
theorem c37_0 : subOK RL s 37 0 ((T.getD 37 []).getD 0 []) = true := by decide +kernel
theorem c37_1 : subOK RL s 37 1 ((T.getD 37 []).getD 1 []) = true := by decide +kernel
theorem c37_2 : subOK RL s 37 2 ((T.getD 37 []).getD 2 []) = true := by decide +kernel
theorem c37_3 : subOK RL s 37 3 ((T.getD 37 []).getD 3 []) = true := by decide +kernel
theorem c37_4 : subOK RL s 37 4 ((T.getD 37 []).getD 4 []) = true := by decide +kernel
theorem c37_5 : subOK RL s 37 5 ((T.getD 37 []).getD 5 []) = true := by decide +kernel
theorem c37_6 : subOK RL s 37 6 ((T.getD 37 []).getD 6 []) = true := by decide +kernel
theorem c37_7 : subOK RL s 37 7 ((T.getD 37 []).getD 7 []) = true := by decide +kernel
theorem c37_8 : subOK RL s 37 8 ((T.getD 37 []).getD 8 []) = true := by decide +kernel
theorem c37_9 : subOK RL s 37 9 ((T.getD 37 []).getD 9 []) = true := by decide +kernel
theorem c37_10 : subOK RL s 37 10 ((T.getD 37 []).getD 10 []) = true := by decide +kernel
theorem c37_11 : subOK RL s 37 11 ((T.getD 37 []).getD 11 []) = true := by decide +kernel
theorem c37_12 : subOK RL s 37 12 ((T.getD 37 []).getD 12 []) = true := by decide +kernel
theorem c37_13 : subOK RL s 37 13 ((T.getD 37 []).getD 13 []) = true := by decide +kernel
theorem c37_14 : subOK RL s 37 14 ((T.getD 37 []).getD 14 []) = true := by decide +kernel
theorem c37 : ChunkSpec RL s 37 (T.getD 37 []) := by
  refine Or.inr fun i hi => ?_
  rw [n37] at hi
  match i, hi with
  | 0, _ => exact c37_0
  | 1, _ => exact c37_1
  | 2, _ => exact c37_2
  | 3, _ => exact c37_3
  | 4, _ => exact c37_4
  | 5, _ => exact c37_5
  | 6, _ => exact c37_6
  | 7, _ => exact c37_7
  | 8, _ => exact c37_8
  | 9, _ => exact c37_9
  | 10, _ => exact c37_10
  | 11, _ => exact c37_11
  | 12, _ => exact c37_12
  | 13, _ => exact c37_13
  | 14, _ => exact c37_14
  | n + 15, h => omega
theorem n38 : (rowCands (qOf s) (pfx (qOf s) 3 38) 3).length = 11 := by decide +kernel
theorem c38_0 : subOK RL s 38 0 ((T.getD 38 []).getD 0 []) = true := by decide +kernel
theorem c38_1 : subOK RL s 38 1 ((T.getD 38 []).getD 1 []) = true := by decide +kernel
theorem c38_2 : subOK RL s 38 2 ((T.getD 38 []).getD 2 []) = true := by decide +kernel
theorem c38_3 : subOK RL s 38 3 ((T.getD 38 []).getD 3 []) = true := by decide +kernel
theorem c38_4 : subOK RL s 38 4 ((T.getD 38 []).getD 4 []) = true := by decide +kernel
theorem c38_5 : subOK RL s 38 5 ((T.getD 38 []).getD 5 []) = true := by decide +kernel
theorem c38_6 : subOK RL s 38 6 ((T.getD 38 []).getD 6 []) = true := by decide +kernel
theorem c38_7 : subOK RL s 38 7 ((T.getD 38 []).getD 7 []) = true := by decide +kernel
theorem c38_8 : subOK RL s 38 8 ((T.getD 38 []).getD 8 []) = true := by decide +kernel
theorem c38_9 : subOK RL s 38 9 ((T.getD 38 []).getD 9 []) = true := by decide +kernel
theorem c38_10 : subOK RL s 38 10 ((T.getD 38 []).getD 10 []) = true := by decide +kernel
theorem c38 : ChunkSpec RL s 38 (T.getD 38 []) := by
  refine Or.inr fun i hi => ?_
  rw [n38] at hi
  match i, hi with
  | 0, _ => exact c38_0
  | 1, _ => exact c38_1
  | 2, _ => exact c38_2
  | 3, _ => exact c38_3
  | 4, _ => exact c38_4
  | 5, _ => exact c38_5
  | 6, _ => exact c38_6
  | 7, _ => exact c38_7
  | 8, _ => exact c38_8
  | 9, _ => exact c38_9
  | 10, _ => exact c38_10
  | n + 11, h => omega
theorem c39 : ChunkSpec RL s 39 (T.getD 39 []) := Or.inl (by decide +kernel)
theorem c40 : ChunkSpec RL s 40 (T.getD 40 []) := Or.inl (by decide +kernel)
theorem c41 : ChunkSpec RL s 41 (T.getD 41 []) := Or.inl (by decide +kernel)
theorem n42 : (rowCands (qOf s) (pfx (qOf s) 3 42) 3).length = 15 := by decide +kernel
theorem c42_0 : subOK RL s 42 0 ((T.getD 42 []).getD 0 []) = true := by decide +kernel
theorem c42_1 : subOK RL s 42 1 ((T.getD 42 []).getD 1 []) = true := by decide +kernel
theorem c42_2 : subOK RL s 42 2 ((T.getD 42 []).getD 2 []) = true := by decide +kernel
theorem c42_3 : subOK RL s 42 3 ((T.getD 42 []).getD 3 []) = true := by decide +kernel
theorem c42_4 : subOK RL s 42 4 ((T.getD 42 []).getD 4 []) = true := by decide +kernel
theorem c42_5 : subOK RL s 42 5 ((T.getD 42 []).getD 5 []) = true := by decide +kernel
theorem c42_6 : subOK RL s 42 6 ((T.getD 42 []).getD 6 []) = true := by decide +kernel
theorem c42_7 : subOK RL s 42 7 ((T.getD 42 []).getD 7 []) = true := by decide +kernel
theorem c42_8 : subOK RL s 42 8 ((T.getD 42 []).getD 8 []) = true := by decide +kernel
theorem c42_9 : subOK RL s 42 9 ((T.getD 42 []).getD 9 []) = true := by decide +kernel
theorem c42_10 : subOK RL s 42 10 ((T.getD 42 []).getD 10 []) = true := by decide +kernel
theorem c42_11 : subOK RL s 42 11 ((T.getD 42 []).getD 11 []) = true := by decide +kernel
theorem c42_12 : subOK RL s 42 12 ((T.getD 42 []).getD 12 []) = true := by decide +kernel
theorem c42_13 : subOK RL s 42 13 ((T.getD 42 []).getD 13 []) = true := by decide +kernel
theorem c42_14 : subOK RL s 42 14 ((T.getD 42 []).getD 14 []) = true := by decide +kernel
theorem c42 : ChunkSpec RL s 42 (T.getD 42 []) := by
  refine Or.inr fun i hi => ?_
  rw [n42] at hi
  match i, hi with
  | 0, _ => exact c42_0
  | 1, _ => exact c42_1
  | 2, _ => exact c42_2
  | 3, _ => exact c42_3
  | 4, _ => exact c42_4
  | 5, _ => exact c42_5
  | 6, _ => exact c42_6
  | 7, _ => exact c42_7
  | 8, _ => exact c42_8
  | 9, _ => exact c42_9
  | 10, _ => exact c42_10
  | 11, _ => exact c42_11
  | 12, _ => exact c42_12
  | 13, _ => exact c42_13
  | 14, _ => exact c42_14
  | n + 15, h => omega
theorem c43 : ChunkSpec RL s 43 (T.getD 43 []) := Or.inl (by decide +kernel)
theorem n44 : (rowCands (qOf s) (pfx (qOf s) 3 44) 3).length = 11 := by decide +kernel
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
  | n + 11, h => omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T12
