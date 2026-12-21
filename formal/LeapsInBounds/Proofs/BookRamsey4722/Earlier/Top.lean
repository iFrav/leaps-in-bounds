module

public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.Defs
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F000
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F001
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F002
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F003
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F004
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F005
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F007
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F008
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F010
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F011
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F013
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F014
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F016
public import LeapsInBounds.Proofs.BookRamsey4722.Earlier.F018

public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Earlier
open LeapsInBounds.Proofs.BookRamseyGen

theorem upper (H : PendOK) : LeapsInBounds.BookRamsey.UpperBound 4 7 22 :=
  upper_of_goodEW vals fs ps M hw (ok H _ (gc (r3 H) (gc (r864 H) (gc (r1308 H) (gc (r1766 H) (gc (r2239 H) (gc (r2738 H) (gc (r3254 H) (gc (r3776 H) (gc (r4288 H) (gc (r4739 H) (gc (r5131 H) (gc (r5471 H) (gc (r5755 H) (gc (r5973 H) (gc (r6134 H) (gn)))))))))))))))) 11 _ _
    ["hnlHhnlGlecOlecN......dwpV..dycH..dwpV.d", "ycH....dycH.dycH....dycH.dycH..........d", "wpV.dycH..dwpV.dycH....dycH.............", "............................."] (by decide +kernel))

end LeapsInBounds.Proofs.BookRamsey4722.Earlier
