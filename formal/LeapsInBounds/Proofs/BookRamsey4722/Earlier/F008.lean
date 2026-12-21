module

public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.Defs
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F007

public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Earlier
open LeapsInBounds.Proofs.BookRamseyGen

theorem r3437 (H : PendOK) : GoodE vals 1284096 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV.dwpV..dwpV.dwpV....dwpV.ebb", "F....dwpV.ebbF.....dycH..ebbF.ebbF.....d", "ycH..ebbF.ebbF...dycH..ebbF....dycH...."] (by decide +kernel)

theorem r3394 (H : PendOK) : GoodE vals 1251328 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV..dwpV.dwpV....dwpV.ebbF....", "dwpV.ebbF......ebbF.ebbF.....dycH..ebbF.", "ebbF...dycH..ebbF.ebbF..ebbF..."] (by decide +kernel)

theorem r3355 (H : PendOK) : GoodE vals 1218560 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV..dwpV.dwpV..dwpV.ebbF....dw", "pV.ebbF......ebbF.ebbF.....dycH..ebbF.eb", "bF...dycH..ebbF.ebbF.dwpV.."] (by decide +kernel)

theorem r3320 (H : PendOK) : GoodE vals 1185792 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV.dwpV..dwpV.ebbF....dwpV.ebb", "F....ebbF.ebbF.....dycH..ebbF.ebbF...dyc", "H..ebbF.ebbF.dwpV.dwpV."] (by decide +kernel)

theorem r3287 (H : PendOK) : GoodE vals 1153024 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV..dwpV.ebbF....dwpV.ebbF....", "ebbF.ebbF......ebbF.ebbF...dycH..ebbF.eb", "bF.dwpV.dwpV."] (by decide +kernel)

theorem r3254 (H : PendOK) : GoodE vals 38912 384 :=
  ok H _ (gc (r3287 H) (gc (r3320 H) (gc (r3355 H) (gc (r3394 H) (gc (r3437 H) (gc (r3484 H) (gc (r3534 H) (gc (r3586 H) (gc (r3637 H) (gc (r3684 H) (gn))))))))))) 8 _ _ [".lecPdwpV.lecPdwpV..dwpV..dwpV..dwpV.ebb", "F..dwpV.ebbF....ebbF.ebbF......ebbF.ebbF", "...dycH..ebbF.ebbF.dwpV.dwpV....dycH...d", "ycH.dycH...dycH.....dycH.dycH...dycH....", ".dycH.......dycH.dycH...dycH.....dycH...", "....dzoT....."] (by decide +kernel)

theorem r3162 (H : PendOK) : GoodE vals 1479680 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dycH...dycH...dycH.....dycH...dy", "cH.dycH...dycH.....dycH.dycH...dycH.....", "dycH...."] (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Earlier
