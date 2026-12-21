module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C000A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C001
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C002A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C003
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C004A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C005A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C006A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C007A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C008
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C009A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C010A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C011
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C012A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C013A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C014
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C015
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C016A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C017
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C018A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C019
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C020A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C021A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C022
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C023A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C024A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C025A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C026A
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C027
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C028

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.All
open LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk

def bs : List Blk := [.r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C000A.es, .p [58806208, 58891460], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C001.es, .p [88612178], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C002A.es, .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C003.es, .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C004A.es, .p [88885104], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C005A.es, .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C006A.es, .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C007A.es, .p [90311617], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C008.es, .p [93127714], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C009A.es, .p [88642584], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C010A.es, .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C011.es, .p [92933136], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C012A.es, .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C013A.es, .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C014.es, .p [92933138], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C015.es, .p [93127716], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C016A.es, .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C017.es, .p [88802531], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C018A.es, .p [92799085], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C019.es, .p [92933784], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C020A.es, .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C021A.es, .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C022.es, .p [92933786], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C023A.es, .p [93006979], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C024A.es, .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C025A.es, .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C026A.es, .p [58893646], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C027.es, .p [73102448], .r LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C028.es]
theorem bs_ok : AllB bs := ⟨LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C000A.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C001.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C002A.es_ok, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C003.es_ok, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C004A.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C005A.es_ok, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C006A.es_ok, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C007A.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C008.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C009A.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C010A.es_ok, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C011.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C012A.es_ok, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C013A.es_ok, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C014.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C015.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C016A.es_ok, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C017.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C018A.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C019.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C020A.es_ok, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C021A.es_ok, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C022.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C023A.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C024A.es_ok, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C025A.es_ok, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C026A.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C027.es_ok, trivial, LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.C028.es_ok, trivial⟩
end LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.K12.All
