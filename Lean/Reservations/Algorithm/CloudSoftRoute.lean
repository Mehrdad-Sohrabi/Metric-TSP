import CloudSoftGeometry
import CloudSoftAccess
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Path and component queries for the soft menu -/
namespace Reservations.Paper.Ribbon
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Price.Exposure
open Column Grid Bands Bands.Residual SmallCut Flex Flex.Measure
set_option maxHeartbeats 1900000
set_option maxRecDepth 8800

abbrev Trail := (ℕ × List Arc) × Cells

def path (t : Trail) (a b i : Cell) :=
  listedIn t.1.1 (access t.1.1 t.1.2 (avoids t.1.1 i t.2) a) b

def regionEdges (v : Rate) (K : Cells) : List Arc :=
  (K.flatMap fun a => K.map fun b => (a,b)).filter (Measure.adjacent v)

def component (v : Rate) (W : Cells) (a : Cell) :=
  W.filter (listedIn v.1.1 (access v.1.1 (regionEdges v W) W a))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {K W : Cells} {U V A : Cell} {G H : SimpleGraph (Piece n)}
    {E : List Arc} {J : Finset (Piece n)}
local notation "v₀" => ((n,cs,xs),s)

theorem path_iff (h : Presents n E H) (read : reads n K = J) (hc : connectedOn H J)
    (hf : H.IsAcyclic) (ha : members n U ∈ J) (hb : members n V ∈ J)
    (off : members n U ≠ members n A) :
    path ((n,E),K) U V A = true ↔ Soft.Avoid H (members n A) (members n U) (members n V) := by
  have start : members n U ∈ reads n (avoids n A K) := by
    rw [avoided,read]
    exact mem_erase.mpr ⟨off,ha⟩
  rw [path,listedIn_iff,← reads_iff,access_iff h start,avoided,read]
  refine ⟨fun r => r.mono (remaining_mono _ (erase_subset_erase _ (subset_univ _))),?_⟩
  intro p
  by_cases eq : members n U = members n V
  · rw [eq]
  obtain ⟨B,sub,seg⟩ := segment_of_reachable ha hb (hc _ ha _ hb)
  have away : members n A ∉ B := fun hi => Soft.separates seg hf eq hi p
  exact (seg.connected _ seg.left _ seg.right).mono (remaining_mono _ (subset_erase.mpr ⟨sub,away⟩))

theorem regionEdges_present (h : Context R cs xs s) (K : Cells) :
    Presents n (regionEdges v₀ K) (remaining R.graph (reads n K)) := by
  intro a b
  rw [adjacent_iff]
  constructor
  · rintro ⟨e,he,eq⟩
    obtain ⟨pair,adj⟩ := List.mem_filter.mp he
    obtain ⟨u,hu,m⟩ := List.mem_flatMap.mp pair
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
    have edge : (remaining R.graph (reads n K)).Adj (members n u) (members n v) :=
      ⟨(h.adjacent_iff _).mp adj, reads_iff.mpr ⟨_,hu,rfl⟩,reads_iff.mpr ⟨_,hv,rfl⟩⟩
    rcases eq with ⟨e,f⟩ | ⟨e,f⟩
    · rw [e,f]; exact edge
    rw [e,f]; exact edge.symm
  intro e
  obtain ⟨u,hu,eu⟩ := reads_iff.mp e.2.1
  obtain ⟨v,hv,ev⟩ := reads_iff.mp e.2.2
  exact ⟨(u,v),List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨_,hu,List.mem_map.mpr ⟨_,hv,rfl⟩⟩,(h.adjacent_iff _).mpr
      (by dsimp; rw [eu,ev];exact e.1)⟩,.inl ⟨eu.symm,ev.symm⟩⟩

def printCells (n : ℕ) (W : Cells) (C : Finset (Piece n)) :=
  W.filter fun a => decide (members n a ∈ C)

theorem printCells_eq {C : Finset (Piece n)} (sub : C ⊆ reads n W) :
    reads n (printCells n W C) = C := by
  ext b
  simp only [reads_iff,printCells,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨_,h⟩,rfl⟩
    exact h
  intro h
  obtain ⟨z,hz,rfl⟩ := reads_iff.mp (sub h)
  exact ⟨z,⟨hz,h⟩,rfl⟩

theorem component_eq (h : Context R cs xs s) (hu : members n U ∈ reads n W) :
    component v₀ W U = printCells n W (cluster R.graph (reads n W) (members n U)) := by
  let G := remaining R.graph (reads n W)
  have twice : remaining G (reads n W) = G := by
    ext a b
    exact ⟨fun e => e.1,fun e => ⟨e,e.2⟩⟩
  apply List.filter_congr
  intro a ha
  apply Bool.eq_iff_iff.mpr
  rw [listedIn_iff,← reads_iff,access_iff (regionEdges_present h W) hu,twice,
    decide_eq_true_eq,mem_cluster,and_iff_right (reads_iff.mpr ⟨_,ha,rfl⟩)]

end
end Reservations.Paper.Ribbon
#print axioms Reservations.Paper.Ribbon.component_eq
#print axioms Reservations.Paper.Ribbon.path_iff
