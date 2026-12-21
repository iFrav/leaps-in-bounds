module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD07

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T07

set_option maxRecDepth 100000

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
theorem n56 : (rowCands (qOf s) (pfx (qOf s) 3 56) 3).length = 15 := by decide +kernel
theorem c56_0 : subOK RL s 56 0 ((T.getD 56 []).getD 0 []) = true := by decide +kernel
theorem c56_1 : subOK RL s 56 1 ((T.getD 56 []).getD 1 []) = true := by decide +kernel
theorem c56_2 : subOK RL s 56 2 ((T.getD 56 []).getD 2 []) = true := by decide +kernel
theorem c56_3 : subOK RL s 56 3 ((T.getD 56 []).getD 3 []) = true := by decide +kernel
theorem c56_4 : subOK RL s 56 4 ((T.getD 56 []).getD 4 []) = true := by decide +kernel
theorem c56_5 : subOK RL s 56 5 ((T.getD 56 []).getD 5 []) = true := by decide +kernel
theorem c56_6 : subOK RL s 56 6 ((T.getD 56 []).getD 6 []) = true := by decide +kernel
theorem c56_7 : subOK RL s 56 7 ((T.getD 56 []).getD 7 []) = true := by decide +kernel
theorem c56_8 : subOK RL s 56 8 ((T.getD 56 []).getD 8 []) = true := by decide +kernel
theorem c56_9 : subOK RL s 56 9 ((T.getD 56 []).getD 9 []) = true := by decide +kernel
theorem c56_10 : subOK RL s 56 10 ((T.getD 56 []).getD 10 []) = true := by decide +kernel
theorem c56_11 : subOK RL s 56 11 ((T.getD 56 []).getD 11 []) = true := by decide +kernel
theorem c56_12 : subOK RL s 56 12 ((T.getD 56 []).getD 12 []) = true := by decide +kernel
theorem c56_13 : subOK RL s 56 13 ((T.getD 56 []).getD 13 []) = true := by decide +kernel
theorem c56_14 : subOK RL s 56 14 ((T.getD 56 []).getD 14 []) = true := by decide +kernel
theorem c56 : ChunkSpec RL s 56 (T.getD 56 []) := by
  refine Or.inr fun i hi => ?_
  rw [n56] at hi
  match i, hi with
  | 0, _ => exact c56_0
  | 1, _ => exact c56_1
  | 2, _ => exact c56_2
  | 3, _ => exact c56_3
  | 4, _ => exact c56_4
  | 5, _ => exact c56_5
  | 6, _ => exact c56_6
  | 7, _ => exact c56_7
  | 8, _ => exact c56_8
  | 9, _ => exact c56_9
  | 10, _ => exact c56_10
  | 11, _ => exact c56_11
  | 12, _ => exact c56_12
  | 13, _ => exact c56_13
  | 14, _ => exact c56_14
  | n + 15, h => omega
theorem n57 : (rowCands (qOf s) (pfx (qOf s) 3 57) 3).length = 11 := by decide +kernel
theorem c57_0 : subOK RL s 57 0 ((T.getD 57 []).getD 0 []) = true := by decide +kernel
theorem c57_1 : subOK RL s 57 1 ((T.getD 57 []).getD 1 []) = true := by decide +kernel
theorem c57_2 : subOK RL s 57 2 ((T.getD 57 []).getD 2 []) = true := by decide +kernel
theorem c57_3 : subOK RL s 57 3 ((T.getD 57 []).getD 3 []) = true := by decide +kernel
theorem c57_4 : subOK RL s 57 4 ((T.getD 57 []).getD 4 []) = true := by decide +kernel
theorem c57_5 : subOK RL s 57 5 ((T.getD 57 []).getD 5 []) = true := by decide +kernel
theorem c57_6 : subOK RL s 57 6 ((T.getD 57 []).getD 6 []) = true := by decide +kernel
theorem c57_7 : subOK RL s 57 7 ((T.getD 57 []).getD 7 []) = true := by decide +kernel
theorem c57_8 : subOK RL s 57 8 ((T.getD 57 []).getD 8 []) = true := by decide +kernel
theorem c57_9 : subOK RL s 57 9 ((T.getD 57 []).getD 9 []) = true := by decide +kernel
theorem c57_10 : subOK RL s 57 10 ((T.getD 57 []).getD 10 []) = true := by decide +kernel
theorem c57 : ChunkSpec RL s 57 (T.getD 57 []) := by
  refine Or.inr fun i hi => ?_
  rw [n57] at hi
  match i, hi with
  | 0, _ => exact c57_0
  | 1, _ => exact c57_1
  | 2, _ => exact c57_2
  | 3, _ => exact c57_3
  | 4, _ => exact c57_4
  | 5, _ => exact c57_5
  | 6, _ => exact c57_6
  | 7, _ => exact c57_7
  | 8, _ => exact c57_8
  | 9, _ => exact c57_9
  | 10, _ => exact c57_10
  | n + 11, h => omega
theorem c58 : ChunkSpec RL s 58 (T.getD 58 []) := Or.inl (by decide +kernel)
theorem c59 : ChunkSpec RL s 59 (T.getD 59 []) := Or.inl (by decide +kernel)
theorem c60 : ChunkSpec RL s 60 (T.getD 60 []) := Or.inl (by decide +kernel)
theorem c61 : ChunkSpec RL s 61 (T.getD 61 []) := Or.inl (by decide +kernel)
theorem c62 : ChunkSpec RL s 62 (T.getD 62 []) := Or.inl (by decide +kernel)
theorem c63 : ChunkSpec RL s 63 (T.getD 63 []) := Or.inl (by decide +kernel)
theorem n64 : (rowCands (qOf s) (pfx (qOf s) 3 64) 3).length = 15 := by decide +kernel
theorem c64_0 : subOK RL s 64 0 ((T.getD 64 []).getD 0 []) = true := by decide +kernel
theorem c64_1 : subOK RL s 64 1 ((T.getD 64 []).getD 1 []) = true := by decide +kernel
theorem c64_2 : subOK RL s 64 2 ((T.getD 64 []).getD 2 []) = true := by decide +kernel
theorem c64_3 : subOK RL s 64 3 ((T.getD 64 []).getD 3 []) = true := by decide +kernel
theorem c64_4 : subOK RL s 64 4 ((T.getD 64 []).getD 4 []) = true := by decide +kernel
theorem c64_5 : subOK RL s 64 5 ((T.getD 64 []).getD 5 []) = true := by decide +kernel
theorem c64_6 : subOK RL s 64 6 ((T.getD 64 []).getD 6 []) = true := by decide +kernel
theorem c64_7 : subOK RL s 64 7 ((T.getD 64 []).getD 7 []) = true := by decide +kernel
theorem c64_8 : subOK RL s 64 8 ((T.getD 64 []).getD 8 []) = true := by decide +kernel
theorem c64_9 : subOK RL s 64 9 ((T.getD 64 []).getD 9 []) = true := by decide +kernel
theorem c64_10 : subOK RL s 64 10 ((T.getD 64 []).getD 10 []) = true := by decide +kernel
theorem c64_11 : subOK RL s 64 11 ((T.getD 64 []).getD 11 []) = true := by decide +kernel
theorem c64_12 : subOK RL s 64 12 ((T.getD 64 []).getD 12 []) = true := by decide +kernel
theorem c64_13 : subOK RL s 64 13 ((T.getD 64 []).getD 13 []) = true := by decide +kernel
theorem c64_14 : subOK RL s 64 14 ((T.getD 64 []).getD 14 []) = true := by decide +kernel
theorem c64 : ChunkSpec RL s 64 (T.getD 64 []) := by
  refine Or.inr fun i hi => ?_
  rw [n64] at hi
  match i, hi with
  | 0, _ => exact c64_0
  | 1, _ => exact c64_1
  | 2, _ => exact c64_2
  | 3, _ => exact c64_3
  | 4, _ => exact c64_4
  | 5, _ => exact c64_5
  | 6, _ => exact c64_6
  | 7, _ => exact c64_7
  | 8, _ => exact c64_8
  | 9, _ => exact c64_9
  | 10, _ => exact c64_10
  | 11, _ => exact c64_11
  | 12, _ => exact c64_12
  | 13, _ => exact c64_13
  | 14, _ => exact c64_14
  | n + 15, h => omega
theorem c65 : ChunkSpec RL s 65 (T.getD 65 []) := Or.inl (by decide +kernel)
theorem c66 : ChunkSpec RL s 66 (T.getD 66 []) := Or.inl (by decide +kernel)
theorem c67 : ChunkSpec RL s 67 (T.getD 67 []) := Or.inl (by decide +kernel)
theorem c68 : ChunkSpec RL s 68 (T.getD 68 []) := Or.inl (by decide +kernel)
theorem c69 : ChunkSpec RL s 69 (T.getD 69 []) := Or.inl (by decide +kernel)
theorem c70 : ChunkSpec RL s 70 (T.getD 70 []) := Or.inl (by decide +kernel)
theorem c71 : ChunkSpec RL s 71 (T.getD 71 []) := Or.inl (by decide +kernel)
theorem c72 : ChunkSpec RL s 72 (T.getD 72 []) := Or.inl (by decide +kernel)
theorem c73 : ChunkSpec RL s 73 (T.getD 73 []) := Or.inl (by decide +kernel)
theorem c74 : ChunkSpec RL s 74 (T.getD 74 []) := Or.inl (by decide +kernel)
theorem c75 : ChunkSpec RL s 75 (T.getD 75 []) := Or.inl (by decide +kernel)
theorem c76 : ChunkSpec RL s 76 (T.getD 76 []) := Or.inl (by decide +kernel)
theorem c77 : ChunkSpec RL s 77 (T.getD 77 []) := Or.inl (by decide +kernel)
theorem c78 : ChunkSpec RL s 78 (T.getD 78 []) := Or.inl (by decide +kernel)
theorem c79 : ChunkSpec RL s 79 (T.getD 79 []) := Or.inl (by decide +kernel)
theorem c80 : ChunkSpec RL s 80 (T.getD 80 []) := Or.inl (by decide +kernel)
theorem c81 : ChunkSpec RL s 81 (T.getD 81 []) := Or.inl (by decide +kernel)
theorem c82 : ChunkSpec RL s 82 (T.getD 82 []) := Or.inl (by decide +kernel)
theorem c83 : ChunkSpec RL s 83 (T.getD 83 []) := Or.inl (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T07
