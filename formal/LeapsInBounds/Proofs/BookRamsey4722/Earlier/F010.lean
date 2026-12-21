module

public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.Defs
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F008
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F009

public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Earlier
open LeapsInBounds.Proofs.BookRamseyGen

theorem r2777 (H : PendOK) : GoodE vals 1217536 384 :=
  ok H _ (gn) 7 _ _ [".dwpV..dwpV..dwpV.dwpV..dwpV.ebbF....dwp", "V.ebbF......ebbF.ebbF.....dycH..ebbF.ebb", "F...dycH..ebbF.ebbF.dwpV.."] (by decide +kernel)

theorem r2738 (H : PendOK) : GoodE vals 37888 384 :=
  ok H _ (gc (r2777 H) (gc (r2815 H) (gc (r2858 H) (gc (r2905 H) (gc (r2956 H) (gc (r3009 H) (gc (r3063 H) (gc (r3115 H) (gc (r3162 H) (gn)))))))))) 8 _ _ [".lecPdwpV.lecPdwpV.lecPdwpV.lecPdwpV..dw", "pV..dwpV.dwpV..dwpV.ebbF....dwpV.ebbF...", ".ebbF.ebbF.....dycH..ebbF.ebbF...dycH..e", "bbF.ebbF.dwpV.dwpV....dycH...dycH.dycH..", ".dycH.....dycH.dycH...dycH.....dycH.....", "..dycH.dycH...dycH.....dycH.......dzoT..", "..."] (by decide +kernel)

theorem r2647 (H : PendOK) : GoodE vals 1511424 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV.dwpV..dycH.dycH...dycH.....dycH..", ".dycH.dycH...dycH.....dycH.dycH...dycH..", "...dzoT...."] (by decide +kernel)

theorem r2601 (H : PendOK) : GoodE vals 1478656 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV.dwpV..dycH..dwpV...dwpV.dwpV..dyc", "H...dycH.....dycH...dycH.dycH...dycH....", ".dycH.dycH...dycH.....dycH...."] (by decide +kernel)

theorem r2551 (H : PendOK) : GoodE vals 1445888 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV.dwpV.dwpV...dwpV..dycH..dwpV...dw", "pV.dwpV..dycH...dycH.....dycH...dycH.dyc", "H...dycH.....dycH.dycH...dycH.....dycH..", ".."] (by decide +kernel)

theorem r2497 (H : PendOK) : GoodE vals 1413120 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV.dwpV.dwpV..dwpV.dwpV.dwpV...dwpV.", ".dycH..dwpV...dwpV.dwpV..dycH...dycH....", ".dycH...dycH.dycH...dycH.....dycH.dycH..", ".dycH.....dycH...."] (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Earlier
