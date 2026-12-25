import CloudJointMateGroveTime
import CloudJointMateSpans
import CloudWallWindow
import CloudWallEntryTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Deciding the residual low-link condition from the listed cities -/
namespace Reservations.Paper.Cable.Mate
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500
open SmallCut (members mem_members)
open Spokes.PieceBudget


def restricted (b : Due.Trial) (z : Due.Zone) (U : Cell) :=
  available (b.1.1,z.1,z.2,U) (Due.limit z.1 b.2)

def outside (n : ℕ) (g : Rows) (R : Cell) (i : ℕ) : Bool :=
  !((List.range n).filter fun k => R.contains k && !(PathBoard.search n g i).contains k).isEmpty

def spans (n : ℕ) (g : Rows) (R : Cell) : Bool :=
  ((List.range n).filter fun i => R.contains i && outside n g R i).isEmpty

def residual (z : Due.Zone) (U : Cell) := z.2.filter fun i => !(U.contains i)

def joined (b : Due.Trial) (z : Due.Zone) (U : Cell) :=
  spans b.1.1.1.1 (restricted b z U) (residual z U)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {j : ℤ} {J : Finset ℤ} {A : ∀ j, Board L j}
  {K : Piece (n+1)} {b : Due.Trial} {z : Due.Zone} {U V : Cell} {Y : Cells}
  (ok : OldRows.Good W b.1) (sim : Due.Simulates d J h b.2)
  (hj : j ∈ J) (w : Due.Describes d j K z)


attribute [local irreducible] PathBoard.search Due.limit available

theorem residual_eq (U : Cell) (hw : Due.Describes d j K z) :
    members (n+1) (residual z U) = K \ members (n+1) U := by
  ext i
  rw [residual,mem_members,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,
    List.contains_iff_mem,←hw.2,mem_sdiff,mem_members,mem_members]

theorem spans_iff_reach {n : ℕ} {F : Labels n} {es : Rows}
    (wf : F ⊆ TSPGap.edgeFinset n) (r : Records F es) (R : Cell) :
    spans n es R = true ↔
      ∀ i ∈ members n R, ∀ k ∈ members n R, (edgeGraph F).Reachable i k := by
  have bad := PathBoard.any_vertex n (fun i => R.contains i && outside n es R i)
  have invert (x : Bool) : x = true ↔ ¬ (!x) = true := by cases x <;> decide
  rw [spans,invert,bad]
  simp only [outside,PathBoard.any_vertex,Bool.and_eq_true]
  simp only [Bool.not_eq_true',←Bool.not_eq_true,
    PathBoard.search_spec wf r,List.contains_iff_mem,mem_members]
  push Not
  rfl

include ok sim hj w

theorem restricted_spec (U : Cell) : Records
    (insideLow c (ceiling d j h) (K \ members (n+1) U)) (restricted b z U) := by
  have bed : Bed T c (d.s j) (ceiling d j h) (K \ members (n+1) U)
      (b.1.1,z.1,z.2,U) (Due.limit z.1 b.2) :=
    ⟨ok.count,ok.cost,ok.tree,congrArg (· \ members (n+1) U) w.2,w.1,
      fun e => (sim _ hj _ w.1 e).1⟩
  exact bed.available_spec

theorem joined_spec (U : Cell) :
    joined b z U = true ↔
      ∀ p ∈ K \ members (n+1) U, ∀ q ∈ K \ members (n+1) U,
        (edgeGraph (insideLow c (ceiling d j h) (K \ members (n+1) U))).Reachable p q := by
  have wf : insideLow c (ceiling d j h) (K \ members (n+1) U) ⊆ TSPGap.edgeFinset (n+1) :=
    (filter_subset _ _).trans (insideEdges_subset _)
  rw [joined,ok.count,spans_iff_reach wf (restricted_spec ok sim hj w U),residual_eq U w]

end
end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.joined_spec
