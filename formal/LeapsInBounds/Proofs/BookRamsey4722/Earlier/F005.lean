module

public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.Defs
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F004

public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Earlier
open LeapsInBounds.Proofs.BookRamseyGen

theorem r4440 (H : PendOK) : GoodE vals 1220608 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV..dwpV.dwpV..dwpV.ebbF....dw", "pV.ebbF......ebbF.ebbF.....dycH..ebbF.eb", "bF...dycH..ebbF.ebbF.dwpV.."] (by decide +kernel)

theorem r4405 (H : PendOK) : GoodE vals 1187840 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV.dwpV..dwpV.dycH....dwpV.ebb", "F....ebbF.ebbF.....dycH..ebbF.ebbF...dyc", "H..ebbF.ebbF.dwpV.dwpV."] (by decide +kernel)

theorem r4372 (H : PendOK) : GoodE vals 1155072 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV..dwpV.dycH....dwpV.dycH....", "dycH.ebbF......ebbF.ebbF...dycH..ebbF.eb", "bF.dwpV.dwpV."] (by decide +kernel)

theorem r4341 (H : PendOK) : GoodE vals 1122304 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV..dwpV.dycH..dwpV.dycH....dy", "cH.dycH......dycH.ebbF...dycH..ebbF.ebbF", ".dwpV.dwpV."] (by decide +kernel)

theorem r4288 (H : PendOK) : GoodE vals 40960 384 :=
  ok H _ (gc (r4341 H) (gc (r4372 H) (gc (r4405 H) (gc (r4440 H) (gc (r4479 H) (gc (r4520 H) (gc (r4562 H) (gc (r4606 H) (gc (r4648 H) (gn)))))))))) 8 _ _ ["...dwpV..dycH..dwpV.dycH....dycH.dycH...", ".dycH.dycH....dycH.dycH.dwpV.dwpV...dwpV", "..dwpV.dycH..dwpV.dycH....dycH.dycH....d", "ycH.dycH...dycH..dycH.ebbF.dwpV.dwpV....", "dycH...dycH.dycH...dycH.....dycH.dycH...", "dycH.....dycH.......dycH.dycH...dycH....", ".dycH.......dycH....."] (by decide +kernel)

theorem r4196 (H : PendOK) : GoodE vals 1416192 384 :=
  ok H _ (gn) 7 _ _ [".......dycH...dycH.....dycH...dycH.dycH.", "..dycH.....dycH.dycH...dycH.....dycH...."] (by decide +kernel)

theorem r4149 (H : PendOK) : GoodE vals 1383424 384 :=
  ok H _ (gn) 7 _ _ [".....dycH..dwpV........dycH...dycH.....d", "ycH...dycH...dycH.....dycH.dycH...dycH..", "...dycH...."] (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Earlier
