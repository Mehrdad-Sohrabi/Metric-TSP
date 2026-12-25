import CloudFlexMarkRun
import CloudJointDyeMark
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Extracting the lists of early-component names from a physical batch -/
namespace Reservations.Paper.Cable.Coloring
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly.Discount.Cutoff
open Assembly.Discount.Cutoff.Batch.Network
open Manuscript.Sparse Manuscript.Sparse.Triangle
set_option maxHeartbeats 1720000
set_option maxRecDepth 11000

def representative (s : Board.Strip) (u : ℕ) : Key :=
  let n := s.2.1.1.length
  (s.1,Fresh.point n (PathBoard.search n s.2.2 u))

def seen (s : PathBoard.Station) (trace : Rows) (u : ℕ) : Bool :=
  s.2.2.2.1.contains u || PathBoard.endpoint s.2.1.2.1.1.length trace u

def entry (tree : Rows) (p : Pins.Occupied) : Entry :=
  let s := Pins.station p
  let trace := PathBoard.corridor tree s
  let visited := (List.range p.2.2.1.1.length).filter (seen s trace)
  (p.1.1.2.1,representative p.2 (Pins.firstCity (Pins.lhs p.1)),
    representative p.2 (Pins.firstCity (Pins.rhs p.1)),visited.map (representative p.2))

def entries (b : OldRows.Layout) : List Entry :=
  let p := OldRows.placeRows 0.025 b
  p.2.2.map (entry p.2.1)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x' : Vec (n+1)} {d : Bands c x'} {hx : x' ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {i : Fin L.m} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {s : Board.Strip}
  {B : Batch W} {b : Pins.Bundle} {p : Fin B.sites.card → Pins.Occupied}

theorem point_exact {m : ℕ} {D : City} {K : Piece m} (live : K.Nonempty)
    (ok : ∀ i : Fin m, D.contains i.val = true ↔ i ∈ K) :
    Fresh.point m D = (K.min' live).val := by
  let a := K.min' live
  let l := (List.range m).filter D.contains
  have mem (u : Fin m) : u.val ∈ l ↔ u ∈ K := by
    unfold l
    rw [List.mem_filter,List.mem_range,and_iff_right u.isLt,ok]
  have hit := (mem a).mpr (min'_mem _ _)
  have sorted : l.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have bound (j : ℕ) (hj : j ∈ l) : a.val ≤ j := by
    have lt := List.mem_range.mp (List.mem_filter.mp hj).1
    exact K.min'_le _ ((mem ⟨j,lt⟩).mp hj)
  change l.getD 0 0 = a.val
  clear mem
  generalize l = ys at sorted bound hit ⊢
  cases ys with
  | nil => contradiction
  | cons v l =>
    have le := bound v (List.mem_cons_self ..)
    change v = _
    rcases List.mem_cons.mp hit with e|e
    · exact e.symm
    exact (((List.pairwise_cons.mp sorted).1 _ e).le).antisymm le

theorem representative_spec (hT : Bands.Greedy L.priorityKey T)
    (ok : ForestAt L T 0.025 code (L.site i).level s) (u : Fin (n+1)) :
    representative s u.val = names L code i u := by
  have wf := subset_edgeFinset_of_isSpanningTree hT.tree
  have v := Early.base_band L i
  simp only [representative,names,token,tip_eq,ok.vertices,ok.level]
  congr 1
  apply point_exact
  intro a
  rw [PathBoard.search_spec (inter_subset_left.trans wf) ok.base,
    localColor,spanAt_mem,←hT.prefix_reach _ (L.lowPrefix_down v.pos)]
  rfl

theorem entry_at (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (ok : Pins.Data B code 0.025 ∅ b p) (tree : Records T b.2.1) (j : Fin B.sites.card) :
    EntryAt L T code (B.pick j) (entry b.2.1 (p j)) := by
  let station := Pins.station (p j)
  let trace := PathBoard.corridor b.2.1 station
  let ls := (List.range (p j).2.2.1.1.length).filter (seen station trace)
  have records := ok.stations full tree
  have r := ok.ports j
  have f := ok.strips j
  have good := B.inc _ (B.mem j)
  have law (a : Fin (n+1)) : a.val ∈ ls ↔ a ∈ traced L T (B.pick j) := by
    have ct : a.val ∈ station.2.2.2.1 ↔ ∃ U ∈ contacts L (B.pick j), a ∈ U :=
      records.both j a
    have paths : Records (spine L T (B.pick j)) trace := records.branch hT j
    have size : station.2.1.2.1.1.length = n+1 := f.vertices
    unfold ls
    rw [List.mem_filter,List.mem_range,f.vertices,and_iff_right a.isLt,
      seen,Bool.or_eq_true,List.contains_iff_mem,ct,size,PathBoard.endpoint_spec paths,
      traced,mem_filter,and_iff_right (mem_univ _)]
  refine ⟨r.rank,?_,?_,?_⟩
  · intro X
    have xl := (L.live_cell (L.final_live (i:=B.pick j) (mem_filter.mp X.final).2)).1.nonempty
    have eq := Pins.firstCity_spec r.left (mem_insert_self ..) good (full _) X xl
    change representative (p j).2 (Pins.firstCity (Pins.lhs (p j).1)) = _
    rw [eq,representative_spec hT f,
      part_eq (Early.base_band L _) (i:=B.pick j) rfl
        (Route.final_cell (mem_filter.mp X.final).2).1 (min'_mem _ xl)]
    rfl
  · intro Y
    have yl := (L.live_cell (L.final_live (i:=B.pick j) (mem_filter.mp Y.final).2)).1.nonempty
    have eq := Pins.firstCity_spec r.right (mem_insert_of_mem (mem_singleton_self _)) good (full _) Y yl
    change representative (p j).2 (Pins.firstCity (Pins.rhs (p j).1)) = _
    rw [eq,representative_spec hT f,
      part_eq (Early.base_band L _) (i:=B.pick j) rfl
        (Route.final_cell (mem_filter.mp Y.final).2).1 (min'_mem _ yl)]
    rfl
  change (ls.map (representative (p j).2)).toFinset = _
  ext a
  rw [List.mem_toFinset,List.mem_map,allNames,mem_image]
  constructor
  · rintro ⟨u,hu,rfl⟩
    have lt : u < n+1 := by
      rw [←f.vertices]
      exact List.mem_range.mp (List.mem_filter.mp hu).1
    exact ⟨⟨u,lt⟩,(law _).mp hu,(representative_spec hT f _).symm⟩
  rintro ⟨u,hu,rfl⟩
  exact ⟨u.val,(law _).mpr hu,representative_spec hT f u⟩

end
end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.entry_at
