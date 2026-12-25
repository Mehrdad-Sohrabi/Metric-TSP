import CloudJointMateJoined
import CloudWallWindowTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact rational test for a good contact child -/
namespace Reservations.Paper.Cable.Mate
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500
open SmallCut (members mem_members)
open Spokes.PieceBudget


def exterior (n : ℕ) (K : Cell) :=
  (List.range n).filter fun i => !(K.contains i)

def escaped (b : Due.Trial) (z : Due.Zone) (U : Cell) :=
  Flex.Measure.pair b.1.1.1 (U,exterior b.1.1.1.1 z.2)

def stillOccupied (n : ℕ) (R : Cell) :=
  !((List.range n).filter (R.contains ·)).isEmpty

def good (b : Due.Trial) (z : Due.Zone) (U : Cell) :=
  decide (escaped b z U ≤ 0.790) &&
    (stillOccupied b.1.1.1.1 (residual z U) && joined b z U)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {j : ℤ} {J : Finset ℤ} {A : ∀ j, Board L j}
  {K : Piece (n+1)} {b : Due.Trial} {z : Due.Zone} {U V : Cell} {Y : Cells}
  (ok : OldRows.Good W b.1) (sim : Due.Simulates d J h b.2)
  (hj : j ∈ J) (w : Due.Describes d j K z)


attribute [local irreducible] Due.limit joined residual Flex.Measure.pair

theorem exterior_eq (n : ℕ) (K : Cell) :
    members n (exterior n K) = (members n K)ᶜ := by
  ext i
  rw [mem_members,exterior,List.mem_filter,List.mem_range,and_iff_right i.isLt,
    Bool.not_eq_true',←Bool.not_eq_true,List.contains_iff_mem,mem_compl,mem_members]

theorem occupied_iff (n : ℕ) (R : Cell) :
    stillOccupied n R = true ↔ (members n R).Nonempty := by
  simp only [stillOccupied,PathBoard.any_vertex,List.contains_iff_mem,Finset.Nonempty,mem_members]

include ok w in
theorem escaped_eq (hU : members (n+1) U ⊆ K) :
    (escaped b z U : ℝ) = pairSum x (members (n+1) U) Kᶜ := by
  have dis : Disjoint (members (n+1) U) (members (n+1) (exterior (n+1) z.2)) := by
    rw [exterior_eq,w.2]
    exact disjoint_left.mpr fun _ h h' => (mem_compl.mp h') (hU h)
  have h := Flex.Measure.pair_eq (p:=(U,exterior (n+1) z.2)) ok.mass b.1.1.1.2.1 dis
  dsimp only at h
  rw [exterior_eq,w.2] at h
  rw [escaped,show b.1.1.1 = (n+1,b.1.1.1.2.1,b.1.1.1.2.2) by
    exact Prod.ext ok.count rfl]
  exact h

include ok sim hj w in
theorem good_spec (hK : K ∈ (A j).pieces (ceiling d j h))
    (hh : h ∈ Set.Ioc 0 0.07204)
    (hu : members (n+1) U ∈ (A j).children (ceiling d j h) K) :
    good b z U = true ↔
      ((Board.locate (A j) hK).chart (window d j hh)).Good (members (n+1) U) := by
  have sub := (A j).child_sub (window d j hh) K hu
  have inside := shore_sub (((A j).locate hK).below (window d j hh)) sub
  rw [good,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,ok.count,occupied_iff,
    residual_eq U w,joined_spec ok sim hj w U,← Rat.cast_le (K:=ℝ),escaped_eq ok w inside,
    physical_good _ _ sub]
  norm_num

end
end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.good_spec
