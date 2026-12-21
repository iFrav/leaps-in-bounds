module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD05

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T05

set_option maxRecDepth 100000

theorem c0 : ChunkSpec RL s 0 (T.getD 0 []) := Or.inl (by decide +kernel)
theorem c1 : ChunkSpec RL s 1 (T.getD 1 []) := Or.inl (by decide +kernel)
theorem c2 : ChunkSpec RL s 2 (T.getD 2 []) := Or.inl (by decide +kernel)
theorem c3 : ChunkSpec RL s 3 (T.getD 3 []) := Or.inl (by decide +kernel)
theorem c4 : ChunkSpec RL s 4 (T.getD 4 []) := Or.inl (by decide +kernel)
theorem c5 : ChunkSpec RL s 5 (T.getD 5 []) := Or.inl (by decide +kernel)
theorem c6 : ChunkSpec RL s 6 (T.getD 6 []) := Or.inl (by decide +kernel)
theorem n7 : (rowCands (qOf s) (pfx (qOf s) 3 7) 3).length = 8 := by decide +kernel
theorem c7_0 : subOK RL s 7 0 ((T.getD 7 []).getD 0 []) = true := by decide +kernel
theorem c7_1 : subOK RL s 7 1 ((T.getD 7 []).getD 1 []) = true := by decide +kernel
theorem c7_2 : subOK RL s 7 2 ((T.getD 7 []).getD 2 []) = true := by decide +kernel
theorem c7_3 : subOK RL s 7 3 ((T.getD 7 []).getD 3 []) = true := by decide +kernel
theorem c7_4 : subOK RL s 7 4 ((T.getD 7 []).getD 4 []) = true := by decide +kernel
theorem c7_5 : subOK RL s 7 5 ((T.getD 7 []).getD 5 []) = true := by decide +kernel
theorem c7_6 : subOK RL s 7 6 ((T.getD 7 []).getD 6 []) = true := by decide +kernel
theorem c7_7 : subOK RL s 7 7 ((T.getD 7 []).getD 7 []) = true := by decide +kernel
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
  | n + 8, h => omega
theorem c8 : ChunkSpec RL s 8 (T.getD 8 []) := Or.inl (by decide +kernel)
theorem c9 : ChunkSpec RL s 9 (T.getD 9 []) := Or.inl (by decide +kernel)
theorem n10 : (rowCands (qOf s) (pfx (qOf s) 3 10) 3).length = 4 := by decide +kernel
theorem c10_0 : subOK RL s 10 0 ((T.getD 10 []).getD 0 []) = true := by decide +kernel
theorem c10_1 : subOK RL s 10 1 ((T.getD 10 []).getD 1 []) = true := by decide +kernel
theorem c10_2 : subOK RL s 10 2 ((T.getD 10 []).getD 2 []) = true := by decide +kernel
theorem c10_3 : subOK RL s 10 3 ((T.getD 10 []).getD 3 []) = true := by decide +kernel
theorem c10 : ChunkSpec RL s 10 (T.getD 10 []) := by
  refine Or.inr fun i hi => ?_
  rw [n10] at hi
  match i, hi with
  | 0, _ => exact c10_0
  | 1, _ => exact c10_1
  | 2, _ => exact c10_2
  | 3, _ => exact c10_3
  | n + 4, h => omega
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
theorem c23 : ChunkSpec RL s 23 (T.getD 23 []) := Or.inl (by decide +kernel)
theorem c24 : ChunkSpec RL s 24 (T.getD 24 []) := Or.inl (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T05
