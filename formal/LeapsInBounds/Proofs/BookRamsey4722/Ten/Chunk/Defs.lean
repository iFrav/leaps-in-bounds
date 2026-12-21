module

public import LeapsInBounds.Proofs.BookRamsey4722.Ten.AutsCheck
public import LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk.Keys

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk

open Rows Tabs

structure Pc where
  key : Nat × Nat
  path : List Nat
  hs : List Nat
  n : Nat
  f : Nat
  sx : List (Nat × Nat)

structure Ent where
  rows : List Rw
  e : List Nat
  fact : Nat
  LO : Nat
  HI : Nat
  ok8 : Nat
  ok9 : Nat
  ok10 : Nat
  surv : Nat
  Js : List Nat
  bins : List (Nat × Nat × Nat × Nat)
  low : List Nat
  adj : List Nat
  deg : List Nat
  auts : List (List Nat)
  cs : List Nat
  hs : List Nat
  n : Nat
  f : Nat
  sx : List (Nat × Nat)
  key : Nat
  pcs : List Pc

def Ent.datW (x : Ent) (sx sn : List (Nat × Nat)) : Dat :=
  mkDatX x.adj x.deg x.LO x.HI x.ok8 x.ok9 x.ok10 x.auts 100000000 sx sn

def Ent.dat (x : Ent) : Dat := x.datW x.sx (x.pcs.map Pc.key)

def Ent.s0 (x : Ent) : St := s0Of x.cs x.ok8 x.ok9 x.ok10

def Pc.dat (x : Ent) (pc : Pc) : Dat := x.datW pc.sx []

def Pc.ok (x : Ent) (pc : Pc) : Bool := checkK (pc.dat x) x.s0 pc.hs pc.path pc.key pc.n pc.f

def Ent.keyOK (x : Ent) : Bool :=
  x.e == labsOf (x.key % 65536) && x.fact == factOf (x.key / 65536) &&
    (List.range 10).all fun i => (rowAt x.rows i).a == (rowAt (keyRows (masksOf (x.key / 65536)) (labsOf (x.key % 65536))) i).a

def Ent.rowsOK (x : Ent) : Bool :=
  x.adj == x.rows.map (·.a) && x.deg == x.rows.map (·.d) && x.cs == x.rows.map (·.c)

def Ent.ok (x : Ent) : Bool :=
  x.keyOK && x.rowsOK && tabOK x.rows x.e x.fact x.LO x.HI x.ok8 x.ok9 x.ok10 x.surv x.Js x.bins x.low &&
    autsOK x.rows x.e x.auts && check x.dat x.s0 x.hs x.n x.f

theorem Ent.ok_fields {x : Ent} (h : x.ok = true) :
    x.keyOK = true ∧ x.adj = x.rows.map (·.a) ∧ x.deg = x.rows.map (·.d) ∧ x.cs = x.rows.map (·.c) ∧
      tabOK x.rows x.e x.fact x.LO x.HI x.ok8 x.ok9 x.ok10 x.surv x.Js x.bins x.low = true ∧
      autsOK x.rows x.e x.auts = true ∧ check x.dat x.s0 x.hs x.n x.f = true := by
  simp only [Ent.ok, Ent.rowsOK, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hk, ⟨ha, hd⟩, hc⟩, ht⟩, hau⟩, hch⟩ := h
  exact ⟨hk, ha, hd, hc, ht, hau, hch⟩

def SXOk (d : Dat) : List (Nat × Nat) → Prop
  | [] => True
  | p :: ps => starP d p = true ∧ SXOk d ps

theorem sxOk_mem {d : Dat} : ∀ {l : List (Nat × Nat)}, SXOk d l → ∀ p ∈ l, starP d p = true
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, ⟨h1, h2⟩, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h1
    · exact sxOk_mem h2 p hp

def PcOk (x : Ent) : List Pc → Prop
  | [] => True
  | pc :: l => (pc.ok x = true ∧ SXOk (pc.dat x) pc.sx) ∧ PcOk x l

theorem pcOk_mem {x : Ent} : ∀ {l : List Pc}, PcOk x l → ∀ pc ∈ l, pc.ok x = true ∧ SXOk (pc.dat x) pc.sx
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, ⟨h1, h2⟩, pc, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h1
    · exact pcOk_mem h2 pc hp

def Ent.Good (x : Ent) : Prop := x.ok = true ∧ SXOk x.dat x.sx ∧ PcOk x x.pcs

def AllOk : List Ent → Prop
  | [] => True
  | x :: l => x.Good ∧ AllOk l

theorem allOk_mem : ∀ {l : List Ent}, AllOk l → ∀ x ∈ l, x.Good
  | [], _, _, h => absurd h List.not_mem_nil
  | _ :: _, ⟨h1, h2⟩, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact allOk_mem h2 x hx

theorem allOk_append : ∀ {l l' : List Ent}, AllOk l → AllOk l' → AllOk (l ++ l')
  | [], _, _, h => h
  | _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, allOk_append h2 h⟩

def AllL : List (List Ent) → Prop
  | [] => True
  | l :: ls => AllOk l ∧ AllL ls

theorem allOk_flatten : ∀ {ls : List (List Ent)}, AllL ls → AllOk ls.flatten
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => by rw [List.flatten_cons]; exact allOk_append h1 (allOk_flatten h2)

inductive Blk where
  | r (es : List Ent)
  | p (ks : List Nat)

def Blk.keys : Blk → List Nat
  | .r es => es.map Ent.key
  | .p ks => ks

def Blk.pre : Blk → List Nat
  | .r _ => []
  | .p ks => ks

def Blk.Ok : Blk → Prop
  | .r es => AllOk es
  | .p _ => True

def AllB : List Blk → Prop
  | [] => True
  | b :: bs => b.Ok ∧ AllB bs

def AllBL : List (List Blk) → Prop
  | [] => True
  | l :: ls => AllB l ∧ AllBL ls

theorem allB_append : ∀ {l l' : List Blk}, AllB l → AllB l' → AllB (l ++ l')
  | [], _, _, h => h
  | _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, allB_append h2 h⟩

theorem allB_flatten : ∀ {ls : List (List Blk)}, AllBL ls → AllB ls.flatten
  | [], _ => trivial
  | _ :: _, ⟨h1, h2⟩ => by rw [List.flatten_cons]; exact allB_append h1 (allB_flatten h2)

def preKeys (bs : List Blk) : List Nat := (bs.map Blk.pre).flatten

end LeapsInBounds.Proofs.BookRamsey4722.Ten.Chunk
