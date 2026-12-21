module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabD13

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T13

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
theorem n9 : (rowCands (qOf s) (pfx (qOf s) 3 9) 3).length = 11 := by decide +kernel
theorem c9_0 : subOK RL s 9 0 ((T.getD 9 []).getD 0 []) = true := by decide +kernel
theorem c9_1 : subOK RL s 9 1 ((T.getD 9 []).getD 1 []) = true := by decide +kernel
theorem c9_2 : subOK RL s 9 2 ((T.getD 9 []).getD 2 []) = true := by decide +kernel
theorem c9_3 : subOK RL s 9 3 ((T.getD 9 []).getD 3 []) = true := by decide +kernel
theorem c9_4 : subOK RL s 9 4 ((T.getD 9 []).getD 4 []) = true := by decide +kernel
theorem c9_5 : subOK RL s 9 5 ((T.getD 9 []).getD 5 []) = true := by decide +kernel
theorem c9_6 : subOK RL s 9 6 ((T.getD 9 []).getD 6 []) = true := by decide +kernel
theorem c9_7 : subOK RL s 9 7 ((T.getD 9 []).getD 7 []) = true := by decide +kernel
theorem c9_8 : subOK RL s 9 8 ((T.getD 9 []).getD 8 []) = true := by decide +kernel
theorem c9_9 : subOK RL s 9 9 ((T.getD 9 []).getD 9 []) = true := by decide +kernel
theorem c9_10 : subOK RL s 9 10 ((T.getD 9 []).getD 10 []) = true := by decide +kernel
theorem c9 : ChunkSpec RL s 9 (T.getD 9 []) := by
  refine Or.inr fun i hi => ?_
  rw [n9] at hi
  match i, hi with
  | 0, _ => exact c9_0
  | 1, _ => exact c9_1
  | 2, _ => exact c9_2
  | 3, _ => exact c9_3
  | 4, _ => exact c9_4
  | 5, _ => exact c9_5
  | 6, _ => exact c9_6
  | 7, _ => exact c9_7
  | 8, _ => exact c9_8
  | 9, _ => exact c9_9
  | 10, _ => exact c9_10
  | n + 11, h => omega
theorem n10 : (rowCands (qOf s) (pfx (qOf s) 3 10) 3).length = 11 := by decide +kernel
theorem c10_0 : subOK RL s 10 0 ((T.getD 10 []).getD 0 []) = true := by decide +kernel
theorem c10_1 : subOK RL s 10 1 ((T.getD 10 []).getD 1 []) = true := by decide +kernel
theorem c10_2 : subOK RL s 10 2 ((T.getD 10 []).getD 2 []) = true := by decide +kernel
theorem c10_3 : subOK RL s 10 3 ((T.getD 10 []).getD 3 []) = true := by decide +kernel
theorem c10_4 : subOK RL s 10 4 ((T.getD 10 []).getD 4 []) = true := by decide +kernel
theorem c10_5 : subOK RL s 10 5 ((T.getD 10 []).getD 5 []) = true := by decide +kernel
theorem c10_6 : subOK RL s 10 6 ((T.getD 10 []).getD 6 []) = true := by decide +kernel
theorem c10_7 : subOK RL s 10 7 ((T.getD 10 []).getD 7 []) = true := by decide +kernel
theorem c10_8 : subOK RL s 10 8 ((T.getD 10 []).getD 8 []) = true := by decide +kernel
theorem c10_9 : subOK RL s 10 9 ((T.getD 10 []).getD 9 []) = true := by decide +kernel
theorem c10_10 : subOK RL s 10 10 ((T.getD 10 []).getD 10 []) = true := by decide +kernel
theorem c10 : ChunkSpec RL s 10 (T.getD 10 []) := by
  refine Or.inr fun i hi => ?_
  rw [n10] at hi
  match i, hi with
  | 0, _ => exact c10_0
  | 1, _ => exact c10_1
  | 2, _ => exact c10_2
  | 3, _ => exact c10_3
  | 4, _ => exact c10_4
  | 5, _ => exact c10_5
  | 6, _ => exact c10_6
  | 7, _ => exact c10_7
  | 8, _ => exact c10_8
  | 9, _ => exact c10_9
  | 10, _ => exact c10_10
  | n + 11, h => omega
theorem n11 : (rowCands (qOf s) (pfx (qOf s) 3 11) 3).length = 11 := by decide +kernel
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
theorem c11_10 : subOK RL s 11 10 ((T.getD 11 []).getD 10 []) = true := by decide +kernel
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
  | 10, _ => exact c11_10
  | n + 11, h => omega
theorem c12 : ChunkSpec RL s 12 (T.getD 12 []) := Or.inl (by decide +kernel)
theorem c13 : ChunkSpec RL s 13 (T.getD 13 []) := Or.inl (by decide +kernel)
theorem c14 : ChunkSpec RL s 14 (T.getD 14 []) := Or.inl (by decide +kernel)
theorem n15 : (rowCands (qOf s) (pfx (qOf s) 3 15) 3).length = 5 := by decide +kernel
theorem c15_0 : subOK RL s 15 0 ((T.getD 15 []).getD 0 []) = true := by decide +kernel
theorem c15_1 : subOK RL s 15 1 ((T.getD 15 []).getD 1 []) = true := by decide +kernel
theorem c15_2 : subOK RL s 15 2 ((T.getD 15 []).getD 2 []) = true := by decide +kernel
theorem c15_3 : subOK RL s 15 3 ((T.getD 15 []).getD 3 []) = true := by decide +kernel
theorem c15_4 : subOK RL s 15 4 ((T.getD 15 []).getD 4 []) = true := by decide +kernel
theorem c15 : ChunkSpec RL s 15 (T.getD 15 []) := by
  refine Or.inr fun i hi => ?_
  rw [n15] at hi
  match i, hi with
  | 0, _ => exact c15_0
  | 1, _ => exact c15_1
  | 2, _ => exact c15_2
  | 3, _ => exact c15_3
  | 4, _ => exact c15_4
  | n + 5, h => omega
theorem c16 : ChunkSpec RL s 16 (T.getD 16 []) := Or.inl (by decide +kernel)
theorem n17 : (rowCands (qOf s) (pfx (qOf s) 3 17) 3).length = 11 := by decide +kernel
theorem c17_0 : subOK RL s 17 0 ((T.getD 17 []).getD 0 []) = true := by decide +kernel
theorem c17_1 : subOK RL s 17 1 ((T.getD 17 []).getD 1 []) = true := by decide +kernel
theorem c17_2 : subOK RL s 17 2 ((T.getD 17 []).getD 2 []) = true := by decide +kernel
theorem c17_3 : subOK RL s 17 3 ((T.getD 17 []).getD 3 []) = true := by decide +kernel
theorem c17_4 : subOK RL s 17 4 ((T.getD 17 []).getD 4 []) = true := by decide +kernel
theorem c17_5 : subOK RL s 17 5 ((T.getD 17 []).getD 5 []) = true := by decide +kernel
theorem c17_6 : subOK RL s 17 6 ((T.getD 17 []).getD 6 []) = true := by decide +kernel
theorem c17_7 : subOK RL s 17 7 ((T.getD 17 []).getD 7 []) = true := by decide +kernel
theorem c17_8 : subOK RL s 17 8 ((T.getD 17 []).getD 8 []) = true := by decide +kernel
theorem c17_9 : subOK RL s 17 9 ((T.getD 17 []).getD 9 []) = true := by decide +kernel
theorem c17_10 : subOK RL s 17 10 ((T.getD 17 []).getD 10 []) = true := by decide +kernel
theorem c17 : ChunkSpec RL s 17 (T.getD 17 []) := by
  refine Or.inr fun i hi => ?_
  rw [n17] at hi
  match i, hi with
  | 0, _ => exact c17_0
  | 1, _ => exact c17_1
  | 2, _ => exact c17_2
  | 3, _ => exact c17_3
  | 4, _ => exact c17_4
  | 5, _ => exact c17_5
  | 6, _ => exact c17_6
  | 7, _ => exact c17_7
  | 8, _ => exact c17_8
  | 9, _ => exact c17_9
  | 10, _ => exact c17_10
  | n + 11, h => omega
theorem c18 : ChunkSpec RL s 18 (T.getD 18 []) := Or.inl (by decide +kernel)
theorem n19 : (rowCands (qOf s) (pfx (qOf s) 3 19) 3).length = 11 := by decide +kernel
theorem c19_0 : subOK RL s 19 0 ((T.getD 19 []).getD 0 []) = true := by decide +kernel
theorem c19_1 : subOK RL s 19 1 ((T.getD 19 []).getD 1 []) = true := by decide +kernel
theorem c19_2 : subOK RL s 19 2 ((T.getD 19 []).getD 2 []) = true := by decide +kernel
theorem c19_3 : subOK RL s 19 3 ((T.getD 19 []).getD 3 []) = true := by decide +kernel
theorem c19_4 : subOK RL s 19 4 ((T.getD 19 []).getD 4 []) = true := by decide +kernel
theorem c19_5 : subOK RL s 19 5 ((T.getD 19 []).getD 5 []) = true := by decide +kernel
theorem c19_6 : subOK RL s 19 6 ((T.getD 19 []).getD 6 []) = true := by decide +kernel
theorem c19_7 : subOK RL s 19 7 ((T.getD 19 []).getD 7 []) = true := by decide +kernel
theorem c19_8 : subOK RL s 19 8 ((T.getD 19 []).getD 8 []) = true := by decide +kernel
theorem c19_9 : subOK RL s 19 9 ((T.getD 19 []).getD 9 []) = true := by decide +kernel
theorem c19_10 : subOK RL s 19 10 ((T.getD 19 []).getD 10 []) = true := by decide +kernel
theorem c19 : ChunkSpec RL s 19 (T.getD 19 []) := by
  refine Or.inr fun i hi => ?_
  rw [n19] at hi
  match i, hi with
  | 0, _ => exact c19_0
  | 1, _ => exact c19_1
  | 2, _ => exact c19_2
  | 3, _ => exact c19_3
  | 4, _ => exact c19_4
  | 5, _ => exact c19_5
  | 6, _ => exact c19_6
  | 7, _ => exact c19_7
  | 8, _ => exact c19_8
  | 9, _ => exact c19_9
  | 10, _ => exact c19_10
  | n + 11, h => omega
theorem n20 : (rowCands (qOf s) (pfx (qOf s) 3 20) 3).length = 11 := by decide +kernel
theorem c20_0 : subOK RL s 20 0 ((T.getD 20 []).getD 0 []) = true := by decide +kernel
theorem c20_1 : subOK RL s 20 1 ((T.getD 20 []).getD 1 []) = true := by decide +kernel
theorem c20_2 : subOK RL s 20 2 ((T.getD 20 []).getD 2 []) = true := by decide +kernel
theorem c20_3 : subOK RL s 20 3 ((T.getD 20 []).getD 3 []) = true := by decide +kernel
theorem c20_4 : subOK RL s 20 4 ((T.getD 20 []).getD 4 []) = true := by decide +kernel
theorem c20_5 : subOK RL s 20 5 ((T.getD 20 []).getD 5 []) = true := by decide +kernel
theorem c20_6 : subOK RL s 20 6 ((T.getD 20 []).getD 6 []) = true := by decide +kernel
theorem c20_7 : subOK RL s 20 7 ((T.getD 20 []).getD 7 []) = true := by decide +kernel
theorem c20_8 : subOK RL s 20 8 ((T.getD 20 []).getD 8 []) = true := by decide +kernel
theorem c20_9 : subOK RL s 20 9 ((T.getD 20 []).getD 9 []) = true := by decide +kernel
theorem c20_10 : subOK RL s 20 10 ((T.getD 20 []).getD 10 []) = true := by decide +kernel
theorem c20 : ChunkSpec RL s 20 (T.getD 20 []) := by
  refine Or.inr fun i hi => ?_
  rw [n20] at hi
  match i, hi with
  | 0, _ => exact c20_0
  | 1, _ => exact c20_1
  | 2, _ => exact c20_2
  | 3, _ => exact c20_3
  | 4, _ => exact c20_4
  | 5, _ => exact c20_5
  | 6, _ => exact c20_6
  | 7, _ => exact c20_7
  | 8, _ => exact c20_8
  | 9, _ => exact c20_9
  | 10, _ => exact c20_10
  | n + 11, h => omega
theorem n21 : (rowCands (qOf s) (pfx (qOf s) 3 21) 3).length = 6 := by decide +kernel
theorem c21_0 : subOK RL s 21 0 ((T.getD 21 []).getD 0 []) = true := by decide +kernel
theorem c21_1 : subOK RL s 21 1 ((T.getD 21 []).getD 1 []) = true := by decide +kernel
theorem c21_2 : subOK RL s 21 2 ((T.getD 21 []).getD 2 []) = true := by decide +kernel
theorem c21_3 : subOK RL s 21 3 ((T.getD 21 []).getD 3 []) = true := by decide +kernel
theorem c21_4 : subOK RL s 21 4 ((T.getD 21 []).getD 4 []) = true := by decide +kernel
theorem c21_5 : subOK RL s 21 5 ((T.getD 21 []).getD 5 []) = true := by decide +kernel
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
  | n + 6, h => omega
theorem c22 : ChunkSpec RL s 22 (T.getD 22 []) := Or.inl (by decide +kernel)
theorem c23 : ChunkSpec RL s 23 (T.getD 23 []) := Or.inl (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T13
