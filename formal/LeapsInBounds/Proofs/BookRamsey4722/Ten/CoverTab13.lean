module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabP13_0
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabP13_1
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.CoverTabP13_2

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T13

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
  | 13, _ => exact c13
  | 14, _ => exact c14
  | 15, _ => exact c15
  | 16, _ => exact c16
  | 17, _ => exact c17
  | 18, _ => exact c18
  | 19, _ => exact c19
  | 20, _ => exact c20
  | 21, _ => exact c21
  | 22, _ => exact c22
  | 23, _ => exact c23
  | 24, _ => exact c24
  | 25, _ => exact c25
  | 26, _ => exact c26
  | 27, _ => exact c27
  | 28, _ => exact c28
  | 29, _ => exact c29
  | 30, _ => exact c30
  | 31, _ => exact c31
  | 32, _ => exact c32
  | 33, _ => exact c33
  | 34, _ => exact c34
  | 35, _ => exact c35
  | 36, _ => exact c36
  | 37, _ => exact c37
  | 38, _ => exact c38
  | 39, _ => exact c39
  | 40, _ => exact c40
  | 41, _ => exact c41
  | 42, _ => exact c42
  | 43, _ => exact c43
  | 44, _ => exact c44
  | 45, _ => exact c45
  | 46, _ => exact c46
  | 47, _ => exact c47
  | 48, _ => exact c48
  | 49, _ => exact c49
  | 50, _ => exact c50
  | 51, _ => exact c51
  | 52, _ => exact c52
  | 53, _ => exact c53
  | 54, _ => exact c54
  | 55, _ => exact c55
  | 56, _ => exact c56
  | 57, _ => exact c57
  | 58, _ => exact c58
  | 59, _ => exact c59
  | 60, _ => exact c60
  | 61, _ => exact c61
  | 62, _ => exact c62
  | 63, _ => exact c63
  | 64, _ => exact c64
  | 65, _ => exact c65
  | 66, _ => exact c66
  | 67, _ => exact c67
  | 68, _ => exact c68
  | 69, _ => exact c69
  | 70, _ => exact c70
  | 71, _ => exact c71
  | 72, _ => exact c72
  | 73, _ => exact c73
  | 74, _ => exact c74
  | 75, _ => exact c75
  | 76, _ => exact c76
  | 77, _ => exact c77
  | 78, _ => exact c78
  | 79, _ => exact c79
  | 80, _ => exact c80
  | 81, _ => exact c81
  | 82, _ => exact c82
  | 83, _ => exact c83
  | 84, _ => exact c84
  | 85, _ => exact c85
  | n + 86, h => omega

end LeapsInBounds.Proofs.BookRamsey4722.Ten.G10.T13
