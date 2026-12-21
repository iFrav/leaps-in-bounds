module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD10

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T10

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
theorem n11 : (rowCands (qOf s) (pfx (qOf s) 3 11) 3).length = 10 := by decide +kernel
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
  | n + 10, h => omega
theorem c12 : ChunkSpec RL s 12 (T.getD 12 []) := Or.inl (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T10
