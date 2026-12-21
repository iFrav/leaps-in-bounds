module

public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.Defs
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F003

public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Earlier
open LeapsInBounds.Proofs.BookRamseyGen

theorem r4792 (H : PendOK) : GoodE vals 1123328 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV..dwpV.dycH..dwpV.dycH....dy", "cH.dycH......dycH.dycH...dycH..dycH.dycH", ".dwpV.dwpV."] (by decide +kernel)

theorem r4739 (H : PendOK) : GoodE vals 41984 384 :=
  ok H _ (gc (r4792 H) (gc (r4823 H) (gc (r4856 H) (gc (r4891 H) (gc (r4928 H) (gc (r4967 H) (gc (r5006 H) (gc (r5045 H) (gn))))))))) 8 _ _ ["...dwpV..dycH..dwpV.dycH....dycH.dycH...", ".dycH.dycH....dycH.dycH.dwpV.dwpV...dwpV", "..dwpV.dycH..dwpV.dycH....dycH.dycH....d", "ycH.dycH...dycH..dycH.dycH.dwpV.dwpV....", "dycH...dycH...dycH......dycH...dycH.....", "dycH........dycH...dycH.....dycH........", "...."] (by decide +kernel)

theorem r4648 (H : PendOK) : GoodE vals 1384448 384 :=
  ok H _ (gn) 7 _ _ [".......dycH...dycH.....dycH...dycH...dyc", "H.....dycH.dycH...dycH.....dycH...."] (by decide +kernel)

theorem r4606 (H : PendOK) : GoodE vals 1351680 384 :=
  ok H _ (gn) 7 _ _ ["......dwpV.ebbF.....dycH..ebbF....dycH..", ".dycH...dycH.....dycH.dycH...dycH.....dy", "cH...."] (by decide +kernel)

theorem r4562 (H : PendOK) : GoodE vals 1318912 384 :=
  ok H _ (gn) 7 _ _ ["....dwpV.ebbF......dwpV.ebbF.....dycH..e", "bbF.ebbF.....dycH..ebbF....dycH.dycH...d", "ycH.....dycH...."] (by decide +kernel)

theorem r4520 (H : PendOK) : GoodE vals 1286144 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV.dwpV....dwpV.ebbF....dwpV.ebbF...", "..dycH..ebbF.ebbF.....dycH..ebbF.ebbF...", "dycH..ebbF....dycH...."] (by decide +kernel)

theorem r4479 (H : PendOK) : GoodE vals 1253376 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV.dwpV....dwpV.ebbF....dwpV.e", "bbF......ebbF.ebbF.....dycH..ebbF.ebbF..", ".dycH..ebbF.ebbF..ebbF..."] (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Earlier
