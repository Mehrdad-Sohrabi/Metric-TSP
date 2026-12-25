import Shift.Setup
import Reservations.PairOrder

/-!
# Constructing all positive-price regions and their children

A merging interval must contain an edge price. For each distinct
positive label cost compute its grid predecessor, deduplicate the
result, and compare the partitions at consecutive thresholds.
This enumerates no empty runs of geometric levels.
-/

namespace Reservations.ShiftMachine
open Column Turing Turing.MultiTapeTM

abbrev Node := List ℕ
abbrev Nodes := List Node
abbrev Block := ℚ × Node × Nodes
abbrev blockEnc := encPair encRat (encPair natEncoding toursEncoding)
abbrev blocksEnc := encList blockEnc

def scaleAt (s q : ℚ) := q * phase (reduce q) s
def scales (p : Cells.Query) :=
  unique (((levels p.1).filter fun q => decide (0 < q)).map (scaleAt p.2))

def subset (A B : Node) := (A.filter fun i => !(B.contains i)).isEmpty

def children (lower : Nodes) (P : Node) := lower.filter (fun U => subset U P)

def blocks (p : Cells.Query) : List Block :=
  let lower := Cells.partition p
  let upper := Cells.partition (p.1,mu * p.2)
  (upper.filter fun P => !(lower.contains P)).map fun P => (p.2,P,children lower P)

def regions (p : Cells.Query) := (scales p).flatMap fun t => blocks (p.1,t)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair mu reduce phase levels
  Cells.partition

theorem scale_poly :
    ComputableInPolyTime (fun p : ℚ × ℚ => scaleAt p.1 p.2) (encPair encRat encRat) encRat := by
  have ht := snd encRat encRat
  exact rat_mul' ht (phase_poly.comp ((reduce_poly.comp ht).prod (fst encRat encRat)))

theorem scales_poly : ComputableInPolyTime scales Cells.queryEnc vectorEncoding := by
  have hl := levels_poly.comp (fst matrixEncoding encRat)
  have hf := (ComputableInPolyTime.filter (rat_lt' (const 0) id')).comp hl
  exact unique_poly.comp (mapWith scale_poly (snd matrixEncoding encRat) hf)

theorem subset_poly :
    ComputableInPolyTime (fun p : Node × Node => subset p.1 p.2)
      (encPair natEncoding natEncoding) encBool := by
  have hn := bool_not.comp (contains (fst natEncoding encNat) (snd natEncoding encNat))
  have hf := filterWith hn (snd natEncoding natEncoding) (fst natEncoding natEncoding)
  exact (listIsEmpty' encNat).comp hf

theorem children_poly :
    ComputableInPolyTime (fun p : Nodes × Node => children p.1 p.2)
      (encPair toursEncoding natEncoding) toursEncoding := by
  have hs := subset_poly.comp ((snd natEncoding natEncoding).prod (fst natEncoding natEncoding))
  exact filterWith hs (snd toursEncoding natEncoding) (fst toursEncoding natEncoding)

attribute [local irreducible] subset children

theorem blocks_poly : ComputableInPolyTime blocks Cells.queryEnc blocksEnc := by
  have ht := snd matrixEncoding encRat
  have hl := Cells.partition_poly
  have hu := Cells.partition_poly.comp ((fst matrixEncoding encRat).prod (rat_mul' (const mu) ht))
  have hn := bool_not.comp (contains (fst toursEncoding natEncoding) (snd toursEncoding natEncoding))
  have hf := filterWith hn hl hu
  let E := encPair encRat toursEncoding
  have hs := fst E natEncoding
  have hp := snd E natEncoding
  have hc := children_poly.comp (hs.snd'.prod hp)
  have hm := mapWith (hs.fst'.prod (hp.prod hc)) (ht.prod hl) hf
  exact hm.of_enc_eq fun p => by simp only [Function.comp_apply,blocks]

attribute [local irreducible] blocks scales

theorem regions_poly : ComputableInPolyTime regions Cells.queryEnc blocksEnc :=
  flatMapWith blocks_poly (fst matrixEncoding encRat) scales_poly

end

end Reservations.ShiftMachine
