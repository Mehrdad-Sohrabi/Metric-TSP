import PaperRetention
import Reservations.RegionMap

/-!
# Computing each initially retained family

Each result stores the regular threshold and the root-free cells it
retains. The reader adds the full set and every singleton, which are
always retained. The theorem concerns exactly the family of original
cells used by the cover, including its free cells.
-/
namespace Reservations.Paper
open Turing Turing.MultiTapeTM ComputableInPolyTime ShiftMachine
set_option maxHeartbeats 2400000

abbrev Agenda := List (ℚ × Nodes)
abbrev agendaEnc := encList (encPair encRat toursEncoding)
abbrev SweepRoot := SweepInput × ℕ
abbrev sweepRootEnc := encPair sweepEnc encNat

def useCell (p : Raw) (r : ℕ) (z : ℚ) (L : Node) : Bool :=
  !(L.contains r) && decide (marker p L ≤ z)

def initial (p : SweepRoot) (z : ℚ) : Nodes :=
  (cellRows p.1.1).filter (useCell (p.1.1.1,p.1.2) p.2 z)

def agenda (p : SweepRoot) : Agenda :=
  (sweep p.1).map fun z => (z,initial p z)

section
abbrev K := Raw × ℕ × ℚ
abbrev kEnc := encPair suppliedEncoding (encPair encNat encRat)
attribute [local irreducible] encUnary encNat encRat encList encPair cellRows marker sweep

theorem useCell_poly :
    ComputableInPolyTime (fun a : K × Node => useCell a.1.1 a.1.2.1 a.1.2.2 a.2)
      (encPair kEnc natEncoding) encBool := by
  have hp := fst kEnc natEncoding
  have hL := snd kEnc natEncoding
  have avoid := bool_not.comp (contains hL hp.snd'.fst')
  have cost := marker_poly.comp (hp.fst'.prod hL)
  exact bool_and' avoid (rat_le' cost hp.snd'.snd')

attribute [local irreducible] useCell

theorem initial_poly :
    ComputableInPolyTime (fun p : SweepRoot × ℚ => initial p.1 p.2)
      (encPair sweepRootEnc encRat) toursEncoding := by
  have hp := fst sweepRootEnc encRat
  have hx := hp.fst'.fst'
  have hz := snd sweepRootEnc encRat
  have fixed := (hx.fst'.prod hp.fst'.snd').prod (hp.snd'.prod hz)
  exact filterWith useCell_poly fixed (cellRows_poly.comp hx)

attribute [local irreducible] initial

theorem agenda_poly : ComputableInPolyTime agenda sweepRootEnc agendaEnc := by
  have hz := sweep_poly.comp (fst sweepEnc encNat)
  exact mapWith ((snd sweepRootEnc encRat).prod initial_poly) id' hz
end

open Finset TSPGap MetricTSP Laminar
variable {n : ℕ} {c : Prices n} {xs : List ℚ} {s : ℚ}
  {d : Bands (realCost c) (edgeVec n xs)}

def readFamily (n : ℕ) (L : Nodes) : Finset (Finset (Fin n)) :=
  insert univ ((univ.image (fun i => {i})) ∪ family n L)

theorem read_iff (L : Nodes) (U : Finset (Fin n)) :
    U ∈ readFamily n L ↔ U = univ ∨ (∃ v, U = {v}) ∨ ∃ a ∈ L, decode n a = U := by
  rw [readFamily,mem_insert,mem_union,mem_image,mem_family]
  simp only [mem_univ,true_and]
  exact or_congr Iff.rfl (or_congr (exists_congr fun _ => eq_comm) Iff.rfl)

theorem cell_is_node (hc : Metric c) {U : Finset (Fin n)} {i : ℤ}
    (h : d.Cell i U) : U ∈ d.nodes := by
  by_cases hu : U = univ
  · exact hu.symm ▸ mem_insert_self _ _
  obtain ⟨hm,_,ha⟩ := (Grid.shifted_cell (metric_gap hc) d hu).mp h
  obtain ⟨P,hP⟩ := Grid.child_exists (d := d) (metric_gap hc) hm ((d.positive _).trans_le ha)
  exact Bands.node_child P hP

theorem initial_iff (hn : 0 < n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (hs : (s:ℝ) = d.u) (r : Fin n) (m : ℚ) (U : Finset (Fin n)) :
    U ∈ readFamily n (initial (((input c,s),xs),r.val) m) ↔
    U ∈ (ofBands d hn).sets ∧ initKeep (edgeVec n xs) r (Retention.eta m) U := by
  rw [read_iff]
  by_cases ht : U = univ
  · subst U
    exact iff_of_true (.inl rfl) ⟨(ofBands d hn).top,initKeep_top _ _ _⟩
  by_cases hv : ∃ i, U = {i}
  · obtain ⟨v,rfl⟩ := hv
    exact iff_of_true (.inr (.inl ⟨v,rfl⟩))
      ⟨(ofBands d hn).single v,initKeep_single _ _ _ _⟩
  have test (L : Node) (hU : decode n L = U) :
      useCell (input c,xs) r.val m L = true ↔ initKeep (edgeVec n xs) r (Retention.eta m) U := by
    simp only [useCell,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      List.contains_iff_mem,← mem_decode (n := n) (v := r),hU,decide_eq_true_eq,
      initKeep,ht,hv,false_or]
    refine and_congr_right fun hr => ?_
    have he := marker_formula hn c L hl hx
    rw [hU] at he
    rw [lift_pull hr,Twins.pull_cut,Retention.threshold,← Rat.cast_le (K := ℝ),he]
    constructor <;> intro h <;> linarith only [h]
  simp only [ht,hv,false_or]
  constructor
  · rintro ⟨L,hL,hU⟩
    obtain ⟨hrow,keep⟩ := List.mem_filter.mp hL
    have hw : U ∈ d.nodes := hU ▸ no_extra_cells hc hs hrow
    exact ⟨(mem_ofBands d hn).mpr (.inl (Bands.node_level hw ht)),(test L hU).mp keep⟩
  · rintro ⟨hf,hk⟩
    obtain ⟨i,hi⟩ := ((mem_ofBands d hn).mp hf).resolve_right (not_or.mpr ⟨ht,hv⟩)
    obtain ⟨L,hL,hU⟩ := all_cells hc hs (cell_is_node hc hi) ht
    exact ⟨L,List.mem_filter.mpr ⟨hL,(test L hU).mpr hk⟩,hU⟩

theorem agenda_covers (hn : 0 < n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (hs : (s:ℝ) = d.u) (r : Fin n) {z : ℝ} (hz : z ∈ Set.Ico (0:ℝ) 1) :
    ∃ row ∈ agenda (((input c,s),xs),r.val), (row.1:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ U, U ∈ readFamily n row.2 ↔
        U ∈ (ofBands d hn).sets ∧ initKeep (edgeVec n xs) r (Retention.eta z) U := by
  obtain ⟨m,hm,hreg,heq⟩ := represented hn hc hl hx hs hz
  refine ⟨(m,initial (((input c,s),xs),r.val) m),List.mem_map.mpr ⟨m,hm,rfl⟩,hreg,?_⟩
  intro U
  rw [initial_iff hn hc hl hx hs]
  refine and_congr_right fun hu => ?_
  rcases (mem_ofBands d hn).mp hu with ⟨i,hi⟩|h|⟨v,h⟩
  · exact (heq r U (cell_is_node hc hi)).symm
  · subst U
    exact iff_of_true (initKeep_top _ _ _) (initKeep_top _ _ _)
  · subst U
    exact iff_of_true (initKeep_single _ _ _ _) (initKeep_single _ _ _ _)

theorem agenda_machine :
    Machine sweepRootEnc agendaEnc agenda :=
  compile agenda_poly

end Reservations.Paper
#print axioms Reservations.Paper.agenda_machine
#print axioms Reservations.Paper.agenda_covers
