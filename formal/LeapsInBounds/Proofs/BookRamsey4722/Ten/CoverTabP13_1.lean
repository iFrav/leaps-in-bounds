module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD13

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T13

set_option maxRecDepth 100000

theorem c24 : ChunkSpec RL s 24 (T.getD 24 []) := Or.inl (by decide +kernel)
theorem c25 : ChunkSpec RL s 25 (T.getD 25 []) := Or.inl (by decide +kernel)
theorem c26 : ChunkSpec RL s 26 (T.getD 26 []) := Or.inl (by decide +kernel)
theorem c27 : ChunkSpec RL s 27 (T.getD 27 []) := Or.inl (by decide +kernel)
theorem c28 : ChunkSpec RL s 28 (T.getD 28 []) := Or.inl (by decide +kernel)
theorem c29 : ChunkSpec RL s 29 (T.getD 29 []) := Or.inl (by decide +kernel)
theorem c30 : ChunkSpec RL s 30 (T.getD 30 []) := Or.inl (by decide +kernel)
theorem c31 : ChunkSpec RL s 31 (T.getD 31 []) := Or.inl (by decide +kernel)
theorem c32 : ChunkSpec RL s 32 (T.getD 32 []) := Or.inl (by decide +kernel)
theorem c33 : ChunkSpec RL s 33 (T.getD 33 []) := Or.inl (by decide +kernel)
theorem n34 : (rowCands (qOf s) (pfx (qOf s) 3 34) 3).length = 5 := by decide +kernel
theorem c34_0 : subOK RL s 34 0 ((T.getD 34 []).getD 0 []) = true := by decide +kernel
theorem c34_1 : subOK RL s 34 1 ((T.getD 34 []).getD 1 []) = true := by decide +kernel
theorem c34_2 : subOK RL s 34 2 ((T.getD 34 []).getD 2 []) = true := by decide +kernel
theorem c34_3 : subOK RL s 34 3 ((T.getD 34 []).getD 3 []) = true := by decide +kernel
theorem c34_4 : subOK RL s 34 4 ((T.getD 34 []).getD 4 []) = true := by decide +kernel
theorem c34 : ChunkSpec RL s 34 (T.getD 34 []) := by
  refine Or.inr fun i hi => ?_
  rw [n34] at hi
  match i, hi with
  | 0, _ => exact c34_0
  | 1, _ => exact c34_1
  | 2, _ => exact c34_2
  | 3, _ => exact c34_3
  | 4, _ => exact c34_4
  | n + 5, h => omega
theorem c35 : ChunkSpec RL s 35 (T.getD 35 []) := Or.inl (by decide +kernel)
theorem n36 : (rowCands (qOf s) (pfx (qOf s) 3 36) 3).length = 4 := by decide +kernel
theorem c36_0 : subOK RL s 36 0 ((T.getD 36 []).getD 0 []) = true := by decide +kernel
theorem c36_1 : subOK RL s 36 1 ((T.getD 36 []).getD 1 []) = true := by decide +kernel
theorem c36_2 : subOK RL s 36 2 ((T.getD 36 []).getD 2 []) = true := by decide +kernel
theorem c36_3 : subOK RL s 36 3 ((T.getD 36 []).getD 3 []) = true := by decide +kernel
theorem c36 : ChunkSpec RL s 36 (T.getD 36 []) := by
  refine Or.inr fun i hi => ?_
  rw [n36] at hi
  match i, hi with
  | 0, _ => exact c36_0
  | 1, _ => exact c36_1
  | 2, _ => exact c36_2
  | 3, _ => exact c36_3
  | n + 4, h => omega
theorem c37 : ChunkSpec RL s 37 (T.getD 37 []) := Or.inl (by decide +kernel)
theorem c38 : ChunkSpec RL s 38 (T.getD 38 []) := Or.inl (by decide +kernel)
theorem c39 : ChunkSpec RL s 39 (T.getD 39 []) := Or.inl (by decide +kernel)
theorem c40 : ChunkSpec RL s 40 (T.getD 40 []) := Or.inl (by decide +kernel)
theorem c41 : ChunkSpec RL s 41 (T.getD 41 []) := Or.inl (by decide +kernel)
theorem c42 : ChunkSpec RL s 42 (T.getD 42 []) := Or.inl (by decide +kernel)
theorem c43 : ChunkSpec RL s 43 (T.getD 43 []) := Or.inl (by decide +kernel)
theorem c44 : ChunkSpec RL s 44 (T.getD 44 []) := Or.inl (by decide +kernel)
theorem c45 : ChunkSpec RL s 45 (T.getD 45 []) := Or.inl (by decide +kernel)
theorem c46 : ChunkSpec RL s 46 (T.getD 46 []) := Or.inl (by decide +kernel)
theorem c47 : ChunkSpec RL s 47 (T.getD 47 []) := Or.inl (by decide +kernel)
theorem c48 : ChunkSpec RL s 48 (T.getD 48 []) := Or.inl (by decide +kernel)
theorem c49 : ChunkSpec RL s 49 (T.getD 49 []) := Or.inl (by decide +kernel)
theorem c50 : ChunkSpec RL s 50 (T.getD 50 []) := Or.inl (by decide +kernel)
theorem c51 : ChunkSpec RL s 51 (T.getD 51 []) := Or.inl (by decide +kernel)
theorem c52 : ChunkSpec RL s 52 (T.getD 52 []) := Or.inl (by decide +kernel)
theorem n53 : (rowCands (qOf s) (pfx (qOf s) 3 53) 3).length = 5 := by decide +kernel
theorem c53_0 : subOK RL s 53 0 ((T.getD 53 []).getD 0 []) = true := by decide +kernel
theorem c53_1 : subOK RL s 53 1 ((T.getD 53 []).getD 1 []) = true := by decide +kernel
theorem c53_2 : subOK RL s 53 2 ((T.getD 53 []).getD 2 []) = true := by decide +kernel
theorem c53_3 : subOK RL s 53 3 ((T.getD 53 []).getD 3 []) = true := by decide +kernel
theorem c53_4 : subOK RL s 53 4 ((T.getD 53 []).getD 4 []) = true := by decide +kernel
theorem c53 : ChunkSpec RL s 53 (T.getD 53 []) := by
  refine Or.inr fun i hi => ?_
  rw [n53] at hi
  match i, hi with
  | 0, _ => exact c53_0
  | 1, _ => exact c53_1
  | 2, _ => exact c53_2
  | 3, _ => exact c53_3
  | 4, _ => exact c53_4
  | n + 5, h => omega
theorem n54 : (rowCands (qOf s) (pfx (qOf s) 3 54) 3).length = 4 := by decide +kernel
theorem c54_0 : subOK RL s 54 0 ((T.getD 54 []).getD 0 []) = true := by decide +kernel
theorem c54_1 : subOK RL s 54 1 ((T.getD 54 []).getD 1 []) = true := by decide +kernel
theorem c54_2 : subOK RL s 54 2 ((T.getD 54 []).getD 2 []) = true := by decide +kernel
theorem c54_3 : subOK RL s 54 3 ((T.getD 54 []).getD 3 []) = true := by decide +kernel
theorem c54 : ChunkSpec RL s 54 (T.getD 54 []) := by
  refine Or.inr fun i hi => ?_
  rw [n54] at hi
  match i, hi with
  | 0, _ => exact c54_0
  | 1, _ => exact c54_1
  | 2, _ => exact c54_2
  | 3, _ => exact c54_3
  | n + 4, h => omega
theorem c55 : ChunkSpec RL s 55 (T.getD 55 []) := Or.inl (by decide +kernel)
theorem c56 : ChunkSpec RL s 56 (T.getD 56 []) := Or.inl (by decide +kernel)
theorem c57 : ChunkSpec RL s 57 (T.getD 57 []) := Or.inl (by decide +kernel)
theorem c58 : ChunkSpec RL s 58 (T.getD 58 []) := Or.inl (by decide +kernel)
theorem c59 : ChunkSpec RL s 59 (T.getD 59 []) := Or.inl (by decide +kernel)
theorem c60 : ChunkSpec RL s 60 (T.getD 60 []) := Or.inl (by decide +kernel)
theorem c61 : ChunkSpec RL s 61 (T.getD 61 []) := Or.inl (by decide +kernel)
theorem c62 : ChunkSpec RL s 62 (T.getD 62 []) := Or.inl (by decide +kernel)
theorem c63 : ChunkSpec RL s 63 (T.getD 63 []) := Or.inl (by decide +kernel)
theorem c64 : ChunkSpec RL s 64 (T.getD 64 []) := Or.inl (by decide +kernel)
theorem c65 : ChunkSpec RL s 65 (T.getD 65 []) := Or.inl (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T13
