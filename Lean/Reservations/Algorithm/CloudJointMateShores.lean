import CloudJointMateJoinedTime
import CloudKeepMargins
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The child list of a contacted piece from a graph below the band -/
namespace Reservations.Paper.Cable.Mate
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500
open SmallCut (members mem_members)
open Spokes.PieceBudget
open Flex.Measure (reads reads_iff)


def roads (b : Due.Trial) (z : Due.Zone) :=
  available (b.1.1,z.1,List.range b.1.1.1.1,[]) z.1

def children (b : Due.Trial) (z : Due.Zone) :=
  (Due.points b.1.1.1.1 z.2).map (PathBoard.search b.1.1.1.1 (roads b z))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {j : ℤ} {J : Finset ℤ} {A : ∀ j, Board L j}
  {K : Piece (n+1)} {b : Due.Trial} {z : Due.Zone} {U V : Cell} {Y : Cells}
  (ok : OldRows.Good W b.1) (sim : Due.Simulates d J h b.2)
  (hj : j ∈ J) (w : Due.Describes d j K z)


attribute [local irreducible] available PathBoard.search

include ok w

theorem roads_spec : Records (d.F j) (roads b z) := by
  have all : members (n+1) (List.range b.1.1.1.1) \ members (n+1) [] = univ := by
    ext i
    simp only [mem_sdiff,mem_members,List.mem_range,ok.count,i.isLt,List.not_mem_nil,
      not_false_eq_true,and_true,mem_univ]
  have bed : Bed T c (d.s j) (d.s j) univ
      (b.1.1,z.1,List.range b.1.1.1.1,[]) z.1 :=
    ⟨ok.count,ok.cost,ok.tree,all,w.1,fun e => by rw [w.1]⟩
  have h := bed.available_spec
  rw [insideLow,insideEdges_univ] at h
  exact h

theorem city_eq (a : Fin (n+1)) :
    members (n+1) (PathBoard.search (n+1) (roads b z) a.val) = vertex d j a := by
  ext v
  rw [mem_members,← List.contains_iff_mem,PathBoard.search_spec
    (low_subset _ _) (roads_spec ok w) a v,vertex,spanAt_mem,Bands.F]

theorem children_spec : reads (n+1) (children b z) = shores d j K := by
  ext V
  rw [reads_iff,children,ok.count,shores,mem_image]
  constructor
  · rintro ⟨U,hu,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hu
    obtain ⟨lt,m⟩ := List.mem_filter.mp hi
    let a : Fin (n+1) := ⟨i,List.mem_range.mp lt⟩
    refine ⟨a,?_,(city_eq ok w a).symm⟩
    rw [← w.2,mem_members]
    exact List.contains_iff_mem.mp m
  rintro ⟨a,ha,rfl⟩
  rw [← w.2,mem_members] at ha
  exact ⟨_,List.mem_map_of_mem (List.mem_filter.mpr
    ⟨List.mem_range.mpr a.isLt,List.contains_iff_mem.mpr ha⟩),city_eq ok w a⟩

end
end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.children_spec
