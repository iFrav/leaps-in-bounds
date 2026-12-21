module

public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.Defs
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F010

public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Earlier
open LeapsInBounds.Proofs.BookRamseyGen

theorem r2442 (H : PendOK) : GoodE vals 1380352 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV.dwpV..dwpV.dwpV.dwpV..dwpV.dwpV.e", "bbF..dwpV..dycH..dwpV...dwpV.dwpV..dycH.", "..dycH.....dycH...dycH...dycH.....dycH.d", "ycH...dycH.....dycH...."] (by decide +kernel)

theorem r2389 (H : PendOK) : GoodE vals 1347584 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV.dwpV..dwpV.dwpV.dwpV..dwpV.", "dwpV.ebbF..dwpV...dwpV.ebbF..dwpV..dycH.", ".ebbF....dycH...dycH...dycH.....dycH.dyc", "H...dycH.....dycH...."] (by decide +kernel)

theorem r2339 (H : PendOK) : GoodE vals 1314816 384 :=
  ok H _ (gn) 7 _ _ [".dwpV..dwpV..dwpV.dwpV..dwpV.dwpV..dwpV.", "dwpV.ebbF..dwpV...dwpV.ebbF..dwpV..dycH.", ".ebbF.ebbF.....dycH..ebbF....dycH.dycH..", ".dycH.....dycH...."] (by decide +kernel)

theorem r2295 (H : PendOK) : GoodE vals 1282048 384 :=
  ok H _ (gn) 7 _ _ [".dwpV..dwpV.dwpV..dwpV.dwpV..dwpV.dwpV.e", "bbF....dwpV.ebbF..dwpV..dycH..ebbF.ebbF.", "....dycH..ebbF.ebbF...dycH..ebbF....dycH", "...."] (by decide +kernel)

theorem r2256 (H : PendOK) : GoodE vals 1249280 384 :=
  ok H _ (gn) 7 _ _ [".dwpV.dwpV..dwpV.dwpV..dwpV.dwpV.ebbF...", ".dwpV.ebbF..dwpV...ebbF.ebbF.....dycH..e", "bbF.ebbF...dycH..ebbF.ebbF..ebbF..."] (by decide +kernel)

theorem r2239 (H : PendOK) : GoodE vals 36864 384 :=
  ok H _ (gc (r2256 H) (gc (r2295 H) (gc (r2339 H) (gc (r2389 H) (gc (r2442 H) (gc (r2497 H) (gc (r2551 H) (gc (r2601 H) (gc (r2647 H) (gn)))))))))) 8 _ _ [".lecPdwpV.lecPdwpV.lecPdwpV.lecPdwpV.lec", "PdwpV.lecP.dwpV.dwpV.dwpV.dwpV.dwpV.dwpV", ".dwpV.dwpV.dwpV.....dycH...dycH.dycH...d", "ycH.....dycH.dycH...dzoT.....dzoT.......", "dycH.dzoT...dzoT.....dzoT.......dzoT....", "."] (by decide +kernel)

theorem r2152 (H : PendOK) : GoodE vals 1543168 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV.dwpV..dycH.dycH...dzoT....dwpV..d", "ycH.dzoT...dzoT.....dycH.dzoT...dzoT....", ".dzoT...."] (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Earlier
