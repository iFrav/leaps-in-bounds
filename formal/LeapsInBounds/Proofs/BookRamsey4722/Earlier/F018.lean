module

public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.Defs
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F016
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F017

public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Earlier
open LeapsInBounds.Proofs.BookRamseyGen

theorem r205 (H : PendOK) : GoodE vals 1277952 384 :=
  ok H _ (gn) 7 _ _ ["lecP....dzoS...dzoS...ixE.dzoS...ixE.dzo", "S...hkS.ixE.dzoS...hkS.ixE.dzoS...ixE.dz", "oS...dzoS..."] (by decide +kernel)

theorem r171 (H : PendOK) : GoodE vals 1245184 384 :=
  ok H _ (gn) 7 _ _ ["lecP......dzoS...ixE.dzoS...ixE.dzoS...h", "kS.ixE.dzoS...hkS.ixE.dzoS...ixE.dzoS...", "dzoS..."] (by decide +kernel)

theorem r138 (H : PendOK) : GoodE vals 1212416 384 :=
  ok H _ (gn) 7 _ _ ["lecP......ixE...ixE...ixE.ixE...hkS.ixE.", "ixE...hkS.ixE.ixE...ixE.ixE...ixE..."] (by decide +kernel)

theorem r108 (H : PendOK) : GoodE vals 1179648 384 :=
  ok H _ (gn) 7 _ _ ["lecP....ixE...ixE...ixE.ixE...ixE.ixE...", "hkS.ixE.ixE...ixE.ixE...ixE..."] (by decide +kernel)

theorem r79 (H : PendOK) : GoodE vals 1146880 384 :=
  ok H _ (gn) 7 _ _ ["lecP......ixE...ixE.ixE...ixE.ixE...hkS.", "ixE.ixE...ixE.ixE...ixE..."] (by decide +kernel)

theorem r51 (H : PendOK) : GoodE vals 1114112 384 :=
  ok H _ (gn) 7 _ _ ["lecP......ixE...ixE...ixE.ixE...hkS.ixE.", "ixE...ixE.ixE...ixE..."] (by decide +kernel)

theorem r3 (H : PendOK) : GoodE vals 32768 384 :=
  ok H _ (gc (r51 H) (gc (r79 H) (gc (r108 H) (gc (r138 H) (gc (r171 H) (gc (r205 H) (gc (r240 H) (gc (r278 H) (gc (r317 H) (gc (r358 H) (gc (r402 H) (gc (r445 H) (gc (r487 H) (gc (r567 H) (gc (r641 H) (gc (r709 H) (gc (r767 H) (gn)))))))))))))))))) 8 _ _ [".lecP......hkR...hkR.hkR...hkR.hkR...hkR", ".hkR..owgQhkR..lecP....ixE...ixE...ixE.i", "xE...ixE.ixE...ixE.ixE...ixE......hkS.lf", "lI...dycG.lflI...lflI.....dycG.lflI...lf", "lI.....lflI.......dycG.lflI...lflI.....l", "flI.......lflI....."] (by decide +kernel)

end LeapsInBounds.Proofs.BookRamsey4722.Earlier
