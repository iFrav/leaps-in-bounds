module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K14.C000A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K14.C001A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K14.C002A

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K14.All
open LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk

def bs : List Blk := [.r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K14.C000A.es, .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K14.C001A.es, .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K14.C002A.es]
theorem bs_ok : AllB bs := ⟨LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K14.C000A.es_ok, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K14.C001A.es_ok, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K14.C002A.es_ok, trivial⟩
end LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K14.All
