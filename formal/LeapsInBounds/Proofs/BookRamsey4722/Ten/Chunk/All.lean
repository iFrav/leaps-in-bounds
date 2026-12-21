module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K00.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K01.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K02.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K03.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K04.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K05.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K06.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K07.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K08.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K09.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K10.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K11.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K13.All
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K14.All

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk

def allBs : List Blk := [K00.All.bs, K01.All.bs, K02.All.bs, K03.All.bs, K04.All.bs, K05.All.bs, K06.All.bs, K07.All.bs, K08.All.bs, K09.All.bs, K10.All.bs, K11.All.bs, K12.All.bs, K13.All.bs, K14.All.bs].flatten
theorem allBs_ok : AllB allBs := allB_flatten ⟨K00.All.bs_ok, K01.All.bs_ok, K02.All.bs_ok, K03.All.bs_ok, K04.All.bs_ok, K05.All.bs_ok, K06.All.bs_ok, K07.All.bs_ok, K08.All.bs_ok, K09.All.bs_ok, K10.All.bs_ok, K11.All.bs_ok, K12.All.bs_ok, K13.All.bs_ok, K14.All.bs_ok, trivial⟩

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk
