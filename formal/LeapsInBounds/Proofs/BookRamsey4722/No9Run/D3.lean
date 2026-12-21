module

public import LeapsInBounds.Proofs.BookRamsey4722.No9Task

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.No9B

def qQ3 : List Nat := [3, 0, 0, 0, 0, 0, 0, 0, 0]

def recsQ3 : List Rec := [
 ⟨[0, 448, 448, 304, 160, 64, 0, 0, 0], [(⟨unK 0x112222231222223222223112231223223033, 5, unX 5 [0x5a1358c383070ff, 0xc43358c383070ff, 0x3b0549c383070ff, 0x692549c383070ff, 0x992549c383070ff, 0xa52549c383070ff, 0xa8a549c383070ff, 0xa91549c383070ff, 0xc86549c383070ff, 0x358c43c383070ff, 0x58cc43c383070ff]⟩, [3, 1, 1, 3, 3])]⟩,
 ⟨[0, 448, 416, 352, 224, 0, 0, 0, 0], [(⟨unK 0x111322231123223122323222331113113133, 0, unX 0 [0x0]⟩, [1])]⟩,
 ⟨[0, 448, 416, 336, 160, 64, 0, 0, 0], [(⟨unK 0x112222232122223212223212232123213133, 4, unX 4 [0x6c85383070ff, 0x9c85383070ff, 0xa585383070ff, 0xc495383070ff, 0x568c193070ff, 0xc62c193070ff]⟩, [3, 1, 1, 1])]⟩,
 ⟨[0, 448, 416, 336, 96, 128, 0, 0, 0], [(⟨unK 0x112222232123123211323221231223213133, 3, unX 3 [0x5383070ff, 0xc193070ff]⟩, [1, 1])]⟩,
 ⟨[0, 448, 416, 112, 96, 0, 0, 256, 0], []⟩,
 ⟨[0, 448, 56, 48, 32, 0, 384, 256, 0], []⟩]

namespace N3

abbrev C (j : Nat) : Prop := ckT qQ3 recsQ3 j = true

end N3

end LeapsInBounds.Proofs.BookRamsey4722.No9B
