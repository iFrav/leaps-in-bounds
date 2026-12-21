module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD12

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T12

set_option maxRecDepth 100000

theorem c45 : ChunkSpec RL s 45 (T.getD 45 []) := Or.inl (by decide +kernel)
theorem c46 : ChunkSpec RL s 46 (T.getD 46 []) := Or.inl (by decide +kernel)
theorem c47 : ChunkSpec RL s 47 (T.getD 47 []) := Or.inl (by decide +kernel)
theorem c48 : ChunkSpec RL s 48 (T.getD 48 []) := Or.inl (by decide +kernel)
theorem c49 : ChunkSpec RL s 49 (T.getD 49 []) := Or.inl (by decide +kernel)
theorem c50 : ChunkSpec RL s 50 (T.getD 50 []) := Or.inl (by decide +kernel)
theorem c51 : ChunkSpec RL s 51 (T.getD 51 []) := Or.inl (by decide +kernel)
theorem c52 : ChunkSpec RL s 52 (T.getD 52 []) := Or.inl (by decide +kernel)
theorem c53 : ChunkSpec RL s 53 (T.getD 53 []) := Or.inl (by decide +kernel)
theorem c54 : ChunkSpec RL s 54 (T.getD 54 []) := Or.inl (by decide +kernel)
theorem c55 : ChunkSpec RL s 55 (T.getD 55 []) := Or.inl (by decide +kernel)
theorem c56 : ChunkSpec RL s 56 (T.getD 56 []) := Or.inl (by decide +kernel)
theorem c57 : ChunkSpec RL s 57 (T.getD 57 []) := Or.inl (by decide +kernel)
theorem n58 : (rowCands (qOf s) (pfx (qOf s) 3 58) 3).length = 15 := by decide +kernel
theorem c58_0 : subOK RL s 58 0 ((T.getD 58 []).getD 0 []) = true := by decide +kernel
theorem c58_1 : subOK RL s 58 1 ((T.getD 58 []).getD 1 []) = true := by decide +kernel
theorem c58_2 : subOK RL s 58 2 ((T.getD 58 []).getD 2 []) = true := by decide +kernel
theorem c58_3 : subOK RL s 58 3 ((T.getD 58 []).getD 3 []) = true := by decide +kernel
theorem c58_4 : subOK RL s 58 4 ((T.getD 58 []).getD 4 []) = true := by decide +kernel
theorem c58_5 : subOK RL s 58 5 ((T.getD 58 []).getD 5 []) = true := by decide +kernel
theorem c58_6 : subOK RL s 58 6 ((T.getD 58 []).getD 6 []) = true := by decide +kernel
theorem c58_7 : subOK RL s 58 7 ((T.getD 58 []).getD 7 []) = true := by decide +kernel
theorem c58_8 : subOK RL s 58 8 ((T.getD 58 []).getD 8 []) = true := by decide +kernel
theorem c58_9 : subOK RL s 58 9 ((T.getD 58 []).getD 9 []) = true := by decide +kernel
theorem c58_10 : subOK RL s 58 10 ((T.getD 58 []).getD 10 []) = true := by decide +kernel
theorem c58_11 : subOK RL s 58 11 ((T.getD 58 []).getD 11 []) = true := by decide +kernel
theorem c58_12 : subOK RL s 58 12 ((T.getD 58 []).getD 12 []) = true := by decide +kernel
theorem c58_13 : subOK RL s 58 13 ((T.getD 58 []).getD 13 []) = true := by decide +kernel
theorem c58_14 : subOK RL s 58 14 ((T.getD 58 []).getD 14 []) = true := by decide +kernel
theorem c58 : ChunkSpec RL s 58 (T.getD 58 []) := by
  refine Or.inr fun i hi => ?_
  rw [n58] at hi
  match i, hi with
  | 0, _ => exact c58_0
  | 1, _ => exact c58_1
  | 2, _ => exact c58_2
  | 3, _ => exact c58_3
  | 4, _ => exact c58_4
  | 5, _ => exact c58_5
  | 6, _ => exact c58_6
  | 7, _ => exact c58_7
  | 8, _ => exact c58_8
  | 9, _ => exact c58_9
  | 10, _ => exact c58_10
  | 11, _ => exact c58_11
  | 12, _ => exact c58_12
  | 13, _ => exact c58_13
  | 14, _ => exact c58_14
  | n + 15, h => omega
theorem n59 : (rowCands (qOf s) (pfx (qOf s) 3 59) 3).length = 11 := by decide +kernel
theorem c59_0 : subOK RL s 59 0 ((T.getD 59 []).getD 0 []) = true := by decide +kernel
theorem c59_1 : subOK RL s 59 1 ((T.getD 59 []).getD 1 []) = true := by decide +kernel
theorem c59_2 : subOK RL s 59 2 ((T.getD 59 []).getD 2 []) = true := by decide +kernel
theorem c59_3 : subOK RL s 59 3 ((T.getD 59 []).getD 3 []) = true := by decide +kernel
theorem c59_4 : subOK RL s 59 4 ((T.getD 59 []).getD 4 []) = true := by decide +kernel
theorem c59_5 : subOK RL s 59 5 ((T.getD 59 []).getD 5 []) = true := by decide +kernel
theorem c59_6 : subOK RL s 59 6 ((T.getD 59 []).getD 6 []) = true := by decide +kernel
theorem c59_7 : subOK RL s 59 7 ((T.getD 59 []).getD 7 []) = true := by decide +kernel
theorem c59_8 : subOK RL s 59 8 ((T.getD 59 []).getD 8 []) = true := by decide +kernel
theorem c59_9 : subOK RL s 59 9 ((T.getD 59 []).getD 9 []) = true := by decide +kernel
theorem c59_10 : subOK RL s 59 10 ((T.getD 59 []).getD 10 []) = true := by decide +kernel
theorem c59 : ChunkSpec RL s 59 (T.getD 59 []) := by
  refine Or.inr fun i hi => ?_
  rw [n59] at hi
  match i, hi with
  | 0, _ => exact c59_0
  | 1, _ => exact c59_1
  | 2, _ => exact c59_2
  | 3, _ => exact c59_3
  | 4, _ => exact c59_4
  | 5, _ => exact c59_5
  | 6, _ => exact c59_6
  | 7, _ => exact c59_7
  | 8, _ => exact c59_8
  | 9, _ => exact c59_9
  | 10, _ => exact c59_10
  | n + 11, h => omega
theorem c60 : ChunkSpec RL s 60 (T.getD 60 []) := Or.inl (by decide +kernel)
theorem c61 : ChunkSpec RL s 61 (T.getD 61 []) := Or.inl (by decide +kernel)
theorem c62 : ChunkSpec RL s 62 (T.getD 62 []) := Or.inl (by decide +kernel)
theorem c63 : ChunkSpec RL s 63 (T.getD 63 []) := Or.inl (by decide +kernel)
theorem c64 : ChunkSpec RL s 64 (T.getD 64 []) := Or.inl (by decide +kernel)
theorem n65 : (rowCands (qOf s) (pfx (qOf s) 3 65) 3).length = 15 := by decide +kernel
theorem c65_0 : subOK RL s 65 0 ((T.getD 65 []).getD 0 []) = true := by decide +kernel
theorem c65_1 : subOK RL s 65 1 ((T.getD 65 []).getD 1 []) = true := by decide +kernel
theorem c65_2 : subOK RL s 65 2 ((T.getD 65 []).getD 2 []) = true := by decide +kernel
theorem c65_3 : subOK RL s 65 3 ((T.getD 65 []).getD 3 []) = true := by decide +kernel
theorem c65_4 : subOK RL s 65 4 ((T.getD 65 []).getD 4 []) = true := by decide +kernel
theorem c65_5 : subOK RL s 65 5 ((T.getD 65 []).getD 5 []) = true := by decide +kernel
theorem c65_6 : subOK RL s 65 6 ((T.getD 65 []).getD 6 []) = true := by decide +kernel
theorem c65_7 : subOK RL s 65 7 ((T.getD 65 []).getD 7 []) = true := by decide +kernel
theorem c65_8 : subOK RL s 65 8 ((T.getD 65 []).getD 8 []) = true := by decide +kernel
theorem c65_9 : subOK RL s 65 9 ((T.getD 65 []).getD 9 []) = true := by decide +kernel
theorem c65_10 : subOK RL s 65 10 ((T.getD 65 []).getD 10 []) = true := by decide +kernel
theorem c65_11 : subOK RL s 65 11 ((T.getD 65 []).getD 11 []) = true := by decide +kernel
theorem c65_12 : subOK RL s 65 12 ((T.getD 65 []).getD 12 []) = true := by decide +kernel
theorem c65_13 : subOK RL s 65 13 ((T.getD 65 []).getD 13 []) = true := by decide +kernel
theorem c65_14 : subOK RL s 65 14 ((T.getD 65 []).getD 14 []) = true := by decide +kernel
theorem c65 : ChunkSpec RL s 65 (T.getD 65 []) := by
  refine Or.inr fun i hi => ?_
  rw [n65] at hi
  match i, hi with
  | 0, _ => exact c65_0
  | 1, _ => exact c65_1
  | 2, _ => exact c65_2
  | 3, _ => exact c65_3
  | 4, _ => exact c65_4
  | 5, _ => exact c65_5
  | 6, _ => exact c65_6
  | 7, _ => exact c65_7
  | 8, _ => exact c65_8
  | 9, _ => exact c65_9
  | 10, _ => exact c65_10
  | 11, _ => exact c65_11
  | 12, _ => exact c65_12
  | 13, _ => exact c65_13
  | 14, _ => exact c65_14
  | n + 15, h => omega
theorem c66 : ChunkSpec RL s 66 (T.getD 66 []) := Or.inl (by decide +kernel)
theorem c67 : ChunkSpec RL s 67 (T.getD 67 []) := Or.inl (by decide +kernel)
theorem n68 : (rowCands (qOf s) (pfx (qOf s) 3 68) 3).length = 15 := by decide +kernel
theorem c68_0 : subOK RL s 68 0 ((T.getD 68 []).getD 0 []) = true := by decide +kernel
theorem c68_1 : subOK RL s 68 1 ((T.getD 68 []).getD 1 []) = true := by decide +kernel
theorem c68_2 : subOK RL s 68 2 ((T.getD 68 []).getD 2 []) = true := by decide +kernel
theorem c68_3 : subOK RL s 68 3 ((T.getD 68 []).getD 3 []) = true := by decide +kernel
theorem c68_4 : subOK RL s 68 4 ((T.getD 68 []).getD 4 []) = true := by decide +kernel
theorem c68_5 : subOK RL s 68 5 ((T.getD 68 []).getD 5 []) = true := by decide +kernel
theorem c68_6 : subOK RL s 68 6 ((T.getD 68 []).getD 6 []) = true := by decide +kernel
theorem c68_7 : subOK RL s 68 7 ((T.getD 68 []).getD 7 []) = true := by decide +kernel
theorem c68_8 : subOK RL s 68 8 ((T.getD 68 []).getD 8 []) = true := by decide +kernel
theorem c68_9 : subOK RL s 68 9 ((T.getD 68 []).getD 9 []) = true := by decide +kernel
theorem c68_10 : subOK RL s 68 10 ((T.getD 68 []).getD 10 []) = true := by decide +kernel
theorem c68_11 : subOK RL s 68 11 ((T.getD 68 []).getD 11 []) = true := by decide +kernel
theorem c68_12 : subOK RL s 68 12 ((T.getD 68 []).getD 12 []) = true := by decide +kernel
theorem c68_13 : subOK RL s 68 13 ((T.getD 68 []).getD 13 []) = true := by decide +kernel
theorem c68_14 : subOK RL s 68 14 ((T.getD 68 []).getD 14 []) = true := by decide +kernel
theorem c68 : ChunkSpec RL s 68 (T.getD 68 []) := by
  refine Or.inr fun i hi => ?_
  rw [n68] at hi
  match i, hi with
  | 0, _ => exact c68_0
  | 1, _ => exact c68_1
  | 2, _ => exact c68_2
  | 3, _ => exact c68_3
  | 4, _ => exact c68_4
  | 5, _ => exact c68_5
  | 6, _ => exact c68_6
  | 7, _ => exact c68_7
  | 8, _ => exact c68_8
  | 9, _ => exact c68_9
  | 10, _ => exact c68_10
  | 11, _ => exact c68_11
  | 12, _ => exact c68_12
  | 13, _ => exact c68_13
  | 14, _ => exact c68_14
  | n + 15, h => omega
theorem c69 : ChunkSpec RL s 69 (T.getD 69 []) := Or.inl (by decide +kernel)
theorem n70 : (rowCands (qOf s) (pfx (qOf s) 3 70) 3).length = 11 := by decide +kernel
theorem c70_0 : subOK RL s 70 0 ((T.getD 70 []).getD 0 []) = true := by decide +kernel
theorem c70_1 : subOK RL s 70 1 ((T.getD 70 []).getD 1 []) = true := by decide +kernel
theorem c70_2 : subOK RL s 70 2 ((T.getD 70 []).getD 2 []) = true := by decide +kernel
theorem c70_3 : subOK RL s 70 3 ((T.getD 70 []).getD 3 []) = true := by decide +kernel
theorem c70_4 : subOK RL s 70 4 ((T.getD 70 []).getD 4 []) = true := by decide +kernel
theorem c70_5 : subOK RL s 70 5 ((T.getD 70 []).getD 5 []) = true := by decide +kernel
theorem c70_6 : subOK RL s 70 6 ((T.getD 70 []).getD 6 []) = true := by decide +kernel
theorem c70_7 : subOK RL s 70 7 ((T.getD 70 []).getD 7 []) = true := by decide +kernel
theorem c70_8 : subOK RL s 70 8 ((T.getD 70 []).getD 8 []) = true := by decide +kernel
theorem c70_9 : subOK RL s 70 9 ((T.getD 70 []).getD 9 []) = true := by decide +kernel
theorem c70_10 : subOK RL s 70 10 ((T.getD 70 []).getD 10 []) = true := by decide +kernel
theorem c70 : ChunkSpec RL s 70 (T.getD 70 []) := by
  refine Or.inr fun i hi => ?_
  rw [n70] at hi
  match i, hi with
  | 0, _ => exact c70_0
  | 1, _ => exact c70_1
  | 2, _ => exact c70_2
  | 3, _ => exact c70_3
  | 4, _ => exact c70_4
  | 5, _ => exact c70_5
  | 6, _ => exact c70_6
  | 7, _ => exact c70_7
  | 8, _ => exact c70_8
  | 9, _ => exact c70_9
  | 10, _ => exact c70_10
  | n + 11, h => omega
theorem n71 : (rowCands (qOf s) (pfx (qOf s) 3 71) 3).length = 15 := by decide +kernel
theorem c71_0 : subOK RL s 71 0 ((T.getD 71 []).getD 0 []) = true := by decide +kernel
theorem c71_1 : subOK RL s 71 1 ((T.getD 71 []).getD 1 []) = true := by decide +kernel
theorem c71_2 : subOK RL s 71 2 ((T.getD 71 []).getD 2 []) = true := by decide +kernel
theorem c71_3 : subOK RL s 71 3 ((T.getD 71 []).getD 3 []) = true := by decide +kernel
theorem c71_4 : subOK RL s 71 4 ((T.getD 71 []).getD 4 []) = true := by decide +kernel
theorem c71_5 : subOK RL s 71 5 ((T.getD 71 []).getD 5 []) = true := by decide +kernel
theorem c71_6 : subOK RL s 71 6 ((T.getD 71 []).getD 6 []) = true := by decide +kernel
theorem c71_7 : subOK RL s 71 7 ((T.getD 71 []).getD 7 []) = true := by decide +kernel
theorem c71_8 : subOK RL s 71 8 ((T.getD 71 []).getD 8 []) = true := by decide +kernel
theorem c71_9 : subOK RL s 71 9 ((T.getD 71 []).getD 9 []) = true := by decide +kernel
theorem c71_10 : subOK RL s 71 10 ((T.getD 71 []).getD 10 []) = true := by decide +kernel
theorem c71_11 : subOK RL s 71 11 ((T.getD 71 []).getD 11 []) = true := by decide +kernel
theorem c71_12 : subOK RL s 71 12 ((T.getD 71 []).getD 12 []) = true := by decide +kernel
theorem c71_13 : subOK RL s 71 13 ((T.getD 71 []).getD 13 []) = true := by decide +kernel
theorem c71_14 : subOK RL s 71 14 ((T.getD 71 []).getD 14 []) = true := by decide +kernel
theorem c71 : ChunkSpec RL s 71 (T.getD 71 []) := by
  refine Or.inr fun i hi => ?_
  rw [n71] at hi
  match i, hi with
  | 0, _ => exact c71_0
  | 1, _ => exact c71_1
  | 2, _ => exact c71_2
  | 3, _ => exact c71_3
  | 4, _ => exact c71_4
  | 5, _ => exact c71_5
  | 6, _ => exact c71_6
  | 7, _ => exact c71_7
  | 8, _ => exact c71_8
  | 9, _ => exact c71_9
  | 10, _ => exact c71_10
  | 11, _ => exact c71_11
  | 12, _ => exact c71_12
  | 13, _ => exact c71_13
  | 14, _ => exact c71_14
  | n + 15, h => omega
theorem c72 : ChunkSpec RL s 72 (T.getD 72 []) := Or.inl (by decide +kernel)
theorem c73 : ChunkSpec RL s 73 (T.getD 73 []) := Or.inl (by decide +kernel)
theorem c74 : ChunkSpec RL s 74 (T.getD 74 []) := Or.inl (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T12
