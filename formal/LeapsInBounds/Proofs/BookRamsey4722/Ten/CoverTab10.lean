module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabP10_0

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T10

set_option maxRecDepth 100000

theorem ok : TabSpec RL s T := by
  intro k hk
  rw [nP] at hk
  match k, hk with
  | 0, _ => exact c0
  | 1, _ => exact c1
  | 2, _ => exact c2
  | 3, _ => exact c3
  | 4, _ => exact c4
  | 5, _ => exact c5
  | 6, _ => exact c6
  | 7, _ => exact c7
  | 8, _ => exact c8
  | 9, _ => exact c9
  | 10, _ => exact c10
  | 11, _ => exact c11
  | 12, _ => exact c12
  | n + 13, h => omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T10
