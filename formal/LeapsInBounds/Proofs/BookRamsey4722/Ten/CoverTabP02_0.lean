module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD02

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T02

set_option maxRecDepth 100000

theorem c0 : ChunkSpec RL s 0 (T.getD 0 []) := Or.inl (by decide +kernel)
theorem c1 : ChunkSpec RL s 1 (T.getD 1 []) := Or.inl (by decide +kernel)
theorem n2 : (rowCands (qOf s) (pfx (qOf s) 3 2) 3).length = 6 := by decide +kernel
theorem c2_0 : subOK RL s 2 0 ((T.getD 2 []).getD 0 []) = true := by decide +kernel
theorem c2_1 : subOK RL s 2 1 ((T.getD 2 []).getD 1 []) = true := by decide +kernel
theorem c2_2 : subOK RL s 2 2 ((T.getD 2 []).getD 2 []) = true := by decide +kernel
theorem c2_3 : subOK RL s 2 3 ((T.getD 2 []).getD 3 []) = true := by decide +kernel
theorem c2_4 : subOK RL s 2 4 ((T.getD 2 []).getD 4 []) = true := by decide +kernel
theorem c2_5 : subOK RL s 2 5 ((T.getD 2 []).getD 5 []) = true := by decide +kernel
theorem c2 : ChunkSpec RL s 2 (T.getD 2 []) := by
  refine Or.inr fun i hi => ?_
  rw [n2] at hi
  match i, hi with
  | 0, _ => exact c2_0
  | 1, _ => exact c2_1
  | 2, _ => exact c2_2
  | 3, _ => exact c2_3
  | 4, _ => exact c2_4
  | 5, _ => exact c2_5
  | n + 6, h => omega
theorem c3 : ChunkSpec RL s 3 (T.getD 3 []) := Or.inl (by decide +kernel)
theorem c4 : ChunkSpec RL s 4 (T.getD 4 []) := Or.inl (by decide +kernel)
theorem c5 : ChunkSpec RL s 5 (T.getD 5 []) := Or.inl (by decide +kernel)
theorem c6 : ChunkSpec RL s 6 (T.getD 6 []) := Or.inl (by decide +kernel)
theorem c7 : ChunkSpec RL s 7 (T.getD 7 []) := Or.inl (by decide +kernel)
theorem c8 : ChunkSpec RL s 8 (T.getD 8 []) := Or.inl (by decide +kernel)
theorem c9 : ChunkSpec RL s 9 (T.getD 9 []) := Or.inl (by decide +kernel)
theorem c10 : ChunkSpec RL s 10 (T.getD 10 []) := Or.inl (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T02
