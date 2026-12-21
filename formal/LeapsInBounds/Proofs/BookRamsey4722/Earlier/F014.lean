module

public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.Defs
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F013

public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Earlier
open LeapsInBounds.Proofs.BookRamseyGen

theorem r1449 (H : PendOK) : GoodE vals 1411072 384 :=
  ok H _ (gn) 7 _ _ [".dwpV.dzoT..dwpV.dwpV.dwpV..dwpV.dwpV.dw", "pV...dwpV.dwpV.dwpV...dwpV.dwpV.dwpV..dy", "cH....dwpV..dycH.dycH...dycH.....dycH.dy", "cH...dzoT.....dzoT...."] (by decide +kernel)

theorem r1400 (H : PendOK) : GoodE vals 1378304 384 :=
  ok H _ (gn) 7 _ _ [".dwpV.dwpV.dwpV..dwpV.dwpV.dwpV..dwpV.dw", "pV.ebbF..dwpV.dwpV.dwpV...dwpV.dwpV.dwpV", "..dycH....dwpV..dycH...dycH.....dycH.dyc", "H...dycH.....dzoT...."] (by decide +kernel)

theorem r1375 (H : PendOK) : GoodE vals 1345536 384 :=
  ok H _ (gn) 7 _ _ ["lecP.dwpV.dwpV.dwpV.dwpV.dwpV.dwpV..kjR.", "dycH.dycH...kjR.dycH.dycH...dycH.dycH...", "dycH..."] (by decide +kernel)

theorem r1354 (H : PendOK) : GoodE vals 1312768 384 :=
  ok H _ (gn) 7 _ _ ["lecP.dwpV.dwpV.dwpV.dwpV.dwpV.dwpV.dwpV.", ".kjR.dycH.dycH...dycH.dycH...dycH..."] (by decide +kernel)

theorem r1308 (H : PendOK) : GoodE vals 34816 384 :=
  ok H _ (gc (r1354 H) (gc (r1375 H) (gc (r1400 H) (gc (r1449 H) (gc (r1499 H) (gc (r1548 H) (gc (r1597 H) (gc (r1642 H) (gc (r1682 H) (gn)))))))))) 8 _ _ [".dwpV.dwpV.dwpV.lecPdwpV.lecPdwpV.lecP.d", "wpV.dwpV.dwpV.dwpV.dwpV.dwpV.dwpV.dwpV.d", "wpV..lecP.dwpV.dwpV.dwpV.dwpV.dwpV.dwpV.", "dwpV.dwpV..dycH...lecP.dwpV.dwpV.dwpV.dw", "pV.dwpV.dwpV.dwpV..dycH.dycH...dycH.....", "dwpV..dycH.dzoT...dzoT.....dycH.dzoT...d", "zoT.....dzoT.......dzoT.dzoT...dzoT.....", "dzoT.......dzoT....."] (by decide +kernel)

theorem r1230 (H : PendOK) : GoodE vals 1606656 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV.dwpV.dwpV..dzoT....dwpV.dwpV..dzo", "T.....dycH.dzoT...dzoT.....dzoT...."] (by decide +kernel)

theorem r1193 (H : PendOK) : GoodE vals 1573888 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV.dwpV.dwpV.dwpV...dwpV.dwpV.dwpV..", "dzoT....dwpV.dwpV..dzoT.....dycH.dzoT...", "dzoT.....dzoT...."] (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Earlier
