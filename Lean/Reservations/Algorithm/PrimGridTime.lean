import PrimGridCells
import JoinTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat

/-! # Deterministic bit complexity of strict sublevel components -/

namespace Reservations.Cells
open MetricTSP Turing Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] encUnary encNat encRat encList encPair

abbrev queryEnc := encPair matrixEncoding encRat
abbrev rootEnc := encPair queryEnc encNat
abbrev stateEnc := encPair queryEnc natEncoding

theorem count_poly : ComputableInPolyTime count queryEnc encUnary :=
  Prim.cities_poly.comp (normalize_poly.comp (fst matrixEncoding encRat))

theorem edge_poly :
    ComputableInPolyTime (fun p : (Query × ℕ) × ℕ => edge p.1.1 p.1.2 p.2)
      (encPair rootEnc encNat) encBool := by
  have hp := (fst rootEnc encNat).fst'
  have hi := (fst rootEnc encNat).snd'
  have hj := snd rootEnc encNat
  have hw := normalize_poly.comp hp.fst'
  have hd := rat_natCast.comp (multiplier_poly.comp hp.fst'.snd')
  have hc := rat_natCast.comp (lookup_poly.comp (hw.prod (hi.prod hj)))
  exact bool_and' (hi.bne hj) (rat_lt' hc (rat_mul' hd hp.snd'))

theorem seen_poly :
    ComputableInPolyTime (fun p : (Query × List ℕ) × ℕ => seen p.1.1 p.1.2 p.2)
      (encPair stateEnc encNat) encBool := by
  have hp := fst stateEnc encNat
  have hv := snd stateEnc encNat
  have hl := filterWith edge_poly (hp.fst'.prod hv) hp.snd'
  exact bool_or' (contains hp.snd' hv) (bool_not.comp ((listIsEmpty' encNat).comp hl))

theorem step_poly :
    ComputableInPolyTime (fun p : Query × List ℕ => step p.1 p.2) stateEnc natEncoding :=
  filterWith seen_poly id'
    (Join.range_poly.comp (count_poly.comp (fst queryEnc natEncoding)))

attribute [local irreducible] step

theorem search_poly :
    ComputableInPolyTime (fun p : Query × ℕ => search p.1 p.2) rootEnc natEncoding := by
  have hn := count_poly.comp (fst queryEnc encNat)
  have hi := (ComputableInPolyTime.cons encNat).comp ((snd queryEnc encNat).prod (const []))
  have hs := step_poly.comp ((fst rootEnc natEncoding).fst'.prod (snd rootEnc natEncoding))
  refine iterateWithInput_of_bounded_growth (step := fun p : Query × ℕ => step p.1) hn hi hs
    (growth := fun p => (natEncoding (List.range (count p.1))).length)
    ⟨(Join.range_poly.comp hn).polyBounded_length,fun p s => ?_⟩
  unfold step
  exact (length_encList_sublist encNat List.filter_sublist).trans (Nat.le_add_left _ _)

theorem cells_poly : ComputableInPolyTime cells queryEnc toursEncoding :=
  mapWith search_poly id' (Join.range_poly.comp count_poly)

theorem cells_machine :
    Machine queryEnc toursEncoding cells ∧
    ∀ {n : ℕ} (c : Prices n), Metric c → ∀ a : ℚ,
    (cells (input c,a)).length = n ∧ ∀ r : Fin n,
      let cell := (cells (input c,a)).getD r.val []
      cell.Sublist (List.range n) ∧ ∀ v : Fin n, v.val ∈ cell ↔
        (TSPGap.edgeGraph (RecursiveTSP.Price.low (realCost c) a)).Reachable r v :=
  ⟨compile cells_poly,fun _ hc a => cells_spec hc a⟩

end Reservations.Cells
