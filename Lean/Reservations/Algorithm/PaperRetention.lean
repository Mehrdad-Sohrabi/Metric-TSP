import PaperIntervals
import Shift.Regions
import Reservations.FullPrices
import Reservations.GridList

/-!
# The actual retention sweep of §8, in binary rational arithmetic

Use all parent and child cells of the computed positive-price regions.
Free cells occur as children. Singletons and the full vertex set are
always retained. Each cut sum below uses the supplied LP point.
-/
namespace Reservations.Paper
open Turing Turing.MultiTapeTM ComputableInPolyTime ShiftMachine
set_option maxHeartbeats 2400000

abbrev SweepInput := (MatrixInput × ℚ) × List ℚ
abbrev sweepEnc := encPair Cells.queryEnc vectorEncoding

def cellRows (p : MatrixInput × ℚ) : Nodes :=
  (regions p).flatMap fun b => b.2.1 :: b.2.2

def marker (p : Raw) (U : Node) : ℚ :=
  154 * (Cells.measure (p,((0,0),U,[])) - 2)

def boundary (p : SweepInput) : List ℚ :=
  (cellRows p.1).map (marker (p.1.1,p.2))

def sweep (p : SweepInput) : List ℚ := intervals (boundary p)

section
attribute [local irreducible] encUnary encNat encRat encList encPair regions Cells.measure

theorem cellRows_poly : ComputableInPolyTime cellRows Cells.queryEnc toursEncoding := by
  have hi : ComputableInPolyTime (fun b : Block => b) blockEnc blockEnc := id'
  have hs := (ComputableInPolyTime.cons natEncoding).comp (hi.snd'.fst'.prod hi.snd'.snd')
  exact (ComputableInPolyTime.flatten natEncoding).comp
    ((ComputableInPolyTime.map hs).comp regions_poly)

theorem marker_poly :
    ComputableInPolyTime (fun q : Raw × Node => marker q.1 q.2)
      (encPair suppliedEncoding natEncoding) encRat := by
  have hp := fst suppliedEncoding natEncoding
  have hu := snd suppliedEncoding natEncoding
  have hm := Cells.measure_poly.comp (hp.prod ((const (0,0)).prod (hu.prod (const []))))
  exact rat_mul' (const 154) (rat_sub' hm (const 2))

attribute [local irreducible] cellRows marker

theorem boundary_poly : ComputableInPolyTime boundary sweepEnc vectorEncoding := by
  have hp := fst Cells.queryEnc vectorEncoding
  have hx := snd Cells.queryEnc vectorEncoding
  exact mapWith marker_poly (hp.fst'.prod hx) (cellRows_poly.comp hp)

theorem sweep_poly : ComputableInPolyTime sweep sweepEnc vectorEncoding :=
  intervals_poly.comp boundary_poly
end

open TSPGap MetricTSP Finset
variable {n : ℕ} {c : Prices n} {xs : List ℚ}
  {d : Bands (realCost c) (edgeVec n xs)} {s : ℚ}

theorem all_cells (hc : Metric c) (hs : (s:ℝ) = d.u) {U : Finset (Fin n)}
    (hu : U ∈ d.nodes) (hne : U ≠ univ) :
    ∃ L ∈ cellRows (input c,s), decode n L = U := by
  obtain ⟨R,_,hR⟩ := mem_biUnion.mp ((mem_insert.mp hu).resolve_left hne)
  obtain ⟨p,hp,desc⟩ := region_complete hc hs R
  rcases mem_insert.mp hR with rfl | hR
  · exact ⟨p.2.1,List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_self ..⟩,desc.parent⟩
  · rw [← desc.child] at hR
    obtain ⟨L,hL,he⟩ := mem_family.mp hR
    exact ⟨L,List.mem_flatMap.mpr ⟨p,hp,List.mem_cons_of_mem _ hL⟩,he⟩

theorem no_extra_cells (hc : Metric c) (hs : (s:ℝ) = d.u) {L : Node}
    (h : L ∈ cellRows (input c,s)) : decode n L ∈ d.nodes := by
  obtain ⟨p,hp,hp'⟩ := List.mem_flatMap.mp h
  obtain ⟨R,desc⟩ := region_sound hc hs hp
  rcases List.mem_cons.mp hp' with rfl | hL
  · rw [desc.parent]
    exact Bands.node_region R
  · exact Bands.node_child R (desc.child ▸ decode_mem n hL)

theorem marker_formula (hn : 0 < n) (c : Prices n) (L : Node)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) :
    (marker (input c,xs) L : ℝ) = 154 * (cutSum (edgeVec n xs) (decode n L) - 2) := by
  rw [marker,Rat.cast_mul,Rat.cast_sub,shore_mass hn c L hl hx]
  norm_num [decode]

theorem hit_boundary (hn : 0 < n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (hs : (s:ℝ) = d.u) {U : Finset (Fin n)} (hu : U ∈ d.nodes) (hne : U ≠ univ) :
    ∃ t ∈ boundary ((input c,s),xs), (t:ℝ) = 154 * (cutSum (edgeVec n xs) U - 2) := by
  obtain ⟨L,hL,hU⟩ := all_cells hc hs hu hne
  exact ⟨marker (input c,xs) L,List.mem_map.mpr ⟨L,hL,rfl⟩,by rw [marker_formula hn c L hl hx,hU]⟩

theorem lift_pull {r : Fin n} {U : Finset (Fin n)} (hr : r ∉ U) :
    Laminar.Family.lift U = Twins.pull r U := by
  ext v
  induction v using Fin.lastCases with
  | last => simp [Laminar.Family.last_not,hr]
  | cast u => simp [Laminar.Family.mem_lift]

/-- One selected rational point gives identical decisions for the entire
hierarchy, simultaneously for every possible split root. -/
theorem represented (hn : 0 < n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (hs : (s:ℝ) = d.u) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    ∃ m ∈ sweep ((input c,s),xs), (m:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ r : Fin n, ∀ U ∈ d.nodes,
        Laminar.initKeep (edgeVec n xs) r (Retention.eta z) U ↔
        Laminar.initKeep (edgeVec n xs) r (Retention.eta m) U := by
  obtain ⟨m,hm,rep⟩ := represent (boundary ((input c,s),xs)) hz
  refine ⟨m,hm,(regular_interval hm).1,?_⟩
  intro r U hU
  by_cases htop : U = univ
  · simp [Laminar.initKeep,htop]
  by_cases hr : r ∈ U
  · simp [Laminar.initKeep,hr]
  obtain ⟨t,ht,he⟩ := hit_boundary hn hc hl hx hs hU htop
  have h := rep t ht
  rw [he] at h
  rw [Laminar.initKeep,Laminar.initKeep,lift_pull hr,Twins.pull_cut,
    Retention.threshold,Retention.threshold]
  refine or_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl ?_))
  constructor
  · intro hu
    have hh := h.mp (by linarith only [hu])
    linarith only [hh]
  · intro hu
    have hh := h.mpr (by linarith only [hu])
    linarith only [hh]
end Reservations.Paper
