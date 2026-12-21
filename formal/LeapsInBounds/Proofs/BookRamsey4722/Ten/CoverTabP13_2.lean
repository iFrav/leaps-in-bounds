module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD13

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T13

set_option maxRecDepth 100000

theorem c66 : ChunkSpec RL s 66 (T.getD 66 []) := Or.inl (by decide +kernel)
theorem c67 : ChunkSpec RL s 67 (T.getD 67 []) := Or.inl (by decide +kernel)
theorem c68 : ChunkSpec RL s 68 (T.getD 68 []) := Or.inl (by decide +kernel)
theorem c69 : ChunkSpec RL s 69 (T.getD 69 []) := Or.inl (by decide +kernel)
theorem c70 : ChunkSpec RL s 70 (T.getD 70 []) := Or.inl (by decide +kernel)
theorem c71 : ChunkSpec RL s 71 (T.getD 71 []) := Or.inl (by decide +kernel)
theorem c72 : ChunkSpec RL s 72 (T.getD 72 []) := Or.inl (by decide +kernel)
theorem c73 : ChunkSpec RL s 73 (T.getD 73 []) := Or.inl (by decide +kernel)
theorem n74 : (rowCands (qOf s) (pfx (qOf s) 3 74) 3).length = 4 := by decide +kernel
theorem c74_0 : subOK RL s 74 0 ((T.getD 74 []).getD 0 []) = true := by decide +kernel
theorem c74_1 : subOK RL s 74 1 ((T.getD 74 []).getD 1 []) = true := by decide +kernel
theorem c74_2 : subOK RL s 74 2 ((T.getD 74 []).getD 2 []) = true := by decide +kernel
theorem c74_3 : subOK RL s 74 3 ((T.getD 74 []).getD 3 []) = true := by decide +kernel
theorem c74 : ChunkSpec RL s 74 (T.getD 74 []) := by
  refine Or.inr fun i hi => ?_
  rw [n74] at hi
  match i, hi with
  | 0, _ => exact c74_0
  | 1, _ => exact c74_1
  | 2, _ => exact c74_2
  | 3, _ => exact c74_3
  | n + 4, h => omega
theorem c75 : ChunkSpec RL s 75 (T.getD 75 []) := Or.inl (by decide +kernel)
theorem c76 : ChunkSpec RL s 76 (T.getD 76 []) := Or.inl (by decide +kernel)
theorem c77 : ChunkSpec RL s 77 (T.getD 77 []) := Or.inl (by decide +kernel)
theorem c78 : ChunkSpec RL s 78 (T.getD 78 []) := Or.inl (by decide +kernel)
theorem c79 : ChunkSpec RL s 79 (T.getD 79 []) := Or.inl (by decide +kernel)
theorem c80 : ChunkSpec RL s 80 (T.getD 80 []) := Or.inl (by decide +kernel)
theorem c81 : ChunkSpec RL s 81 (T.getD 81 []) := Or.inl (by decide +kernel)
theorem c82 : ChunkSpec RL s 82 (T.getD 82 []) := Or.inl (by decide +kernel)
theorem c83 : ChunkSpec RL s 83 (T.getD 83 []) := Or.inl (by decide +kernel)
theorem c84 : ChunkSpec RL s 84 (T.getD 84 []) := Or.inl (by decide +kernel)
theorem c85 : ChunkSpec RL s 85 (T.getD 85 []) := Or.inl (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T13
