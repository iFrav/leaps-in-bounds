module

public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.Defs
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F000

public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Earlier
open LeapsInBounds.Proofs.BookRamseyGen

theorem r5808 (H : PendOK) : GoodE vals 1126400 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV..dwpV.dycH..dwpV.dycH....dy", "cH.dycH......dycH.dycH...dycH..dycH.dycH", ".dwpV.dwpV."] (by decide +kernel)

theorem r5781 (H : PendOK) : GoodE vals 1093632 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV.dycH..dwpV.dycH....dycH.dyc", "H....dycH.dycH...dycH..dycH.dycH.dwpV.dw", "pV."] (by decide +kernel)

theorem r5755 (H : PendOK) : GoodE vals 45056 384 :=
  ok H _ (gc (r5781 H) (gc (r5808 H) (gc (r5839 H) (gc (r5870 H) (gn))))) 8 _ _ ["...dwpV..dycH..dwpV.dycH....dycH.dycH...", ".dycH.dycH....dycH.dycH.dwpV.dwpV.....dw", "pV.dycH......dycH.dycH.....dycH..dycH.dy", "cH...dycH..dycH.dycH.dwpV.dycH.......dyc", "H.dycH.......dycH.dycH.....dycH.dycH.dyc", "H.........dycH.dycH.....dycH.dycH......"] (by decide +kernel)

theorem r5653 (H : PendOK) : GoodE vals 1256448 384 :=
  ok H _ (gn) 7 _ _ ["....dwpV.dycH......dycH.dycH.....dycH..d", "ycH.dycH...dycH..dycH.dycH..dycH..."] (by decide +kernel)

theorem r5621 (H : PendOK) : GoodE vals 1223680 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV.dycH....dwpV.dycH......dycH.dycH.", "....dycH..dycH.dycH...dycH..dycH.dycH.dw", "pV.."] (by decide +kernel)

theorem r5588 (H : PendOK) : GoodE vals 1190912 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV.dwpV..dwpV.dycH....dwpV.dycH....d", "ycH.dycH.....dycH..dycH.dycH...dycH..dyc", "H.dycH.dwpV.dwpV."] (by decide +kernel)

theorem r5555 (H : PendOK) : GoodE vals 1158144 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV..dwpV.dycH....dwpV.dycH....", "dycH.dycH......dycH.dycH...dycH..dycH.dy", "cH.dwpV.dwpV."] (by decide +kernel)

theorem r5524 (H : PendOK) : GoodE vals 1125376 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV..dwpV.dycH..dwpV.dycH....dy", "cH.dycH......dycH.dycH...dycH..dycH.dycH", ".dwpV.dwpV."] (by decide +kernel)

theorem r5497 (H : PendOK) : GoodE vals 1092608 384 :=
  ok H _ (gn) 7 _ _ ["..dwpV..dwpV.dycH..dwpV.dycH....dycH.dyc", "H....dycH.dycH...dycH..dycH.dycH.dwpV.dw", "pV."] (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Earlier
