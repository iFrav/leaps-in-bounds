module

public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.Defs

public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Earlier
open LeapsInBounds.Proofs.BookRamseyGen

theorem r6160 (H : PendOK) : GoodE vals 1095680 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV.dycH..dwpV.dycH....dycH.dyc", "H....dycH.dycH.....dycH.dycH.dwpV.dwpV."] (by decide +kernel)

theorem r6134 (H : PendOK) : GoodE vals 47104 384 :=
  ok H _ (gc (r6160 H) (gn)) 8 _ _ ["...dwpV..dycH..dwpV.dycH....dycH.dycH...", ".dycH.dycH....dycH.dycH.dwpV.dwpV...dwpV", ".dycH..dwpV.dycH....dycH.dycH......dycH.", "dycH.....dycH.dycH.......dwpV.dycH....dy", "cH.dycH........................"] (by decide +kernel)

theorem r6026 (H : PendOK) : GoodE vals 1127424 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV.dycH..dwpV.dycH....dycH.dyc", "H......dycH.dycH...dycH..dycH.dycH.dwpV.", "dwpV."] (by decide +kernel)

theorem r5999 (H : PendOK) : GoodE vals 1094656 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV.dycH..dwpV.dycH....dycH.dyc", "H....dycH.dycH...dycH..dycH.dycH.dwpV.dw", "pV."] (by decide +kernel)

theorem r5973 (H : PendOK) : GoodE vals 46080 384 :=
  ok H _ (gc (r5999 H) (gc (r6026 H) (gn))) 8 _ _ ["...dwpV..dycH..dwpV.dycH....dycH.dycH...", ".dycH.dycH....dycH.dycH.dwpV.dwpV...dwpV", ".dycH....dwpV.dycH....dycH.dycH......dyc", "H.dycH.....dycH.dycH.dwpV.dwpV.....dwpV.", "dycH....dycH.dycH.......dycH.dycH.....dy", "cH.dycH.dwpV........dycH.dycH.......dycH", ".dycH........"] (by decide +kernel)

theorem r5870 (H : PendOK) : GoodE vals 1191936 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV.dycH....dwpV.dycH....dycH.dycH...", "..dycH..dycH.dycH...dycH..dycH.dycH.dwpV", ".dwpV."] (by decide +kernel)

theorem r5839 (H : PendOK) : GoodE vals 1159168 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV.dycH....dwpV.dycH....dycH.d", "ycH......dycH.dycH...dycH..dycH.dycH.dwp", "V.dwpV."] (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Earlier
