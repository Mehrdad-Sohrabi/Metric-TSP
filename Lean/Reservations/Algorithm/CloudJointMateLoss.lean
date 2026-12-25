import CloudJointMateShores
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing the loss of a piece from rational incidences

Each score uses the public edge costs and the strict physical cutoff.
Equal cells in the input or among the contracted children are counted
only once. -/
namespace Reservations.Paper.Cable.Mate
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500
open SmallCut (members mem_members)
open Spokes.PieceBudget

open Flex.Measure (reads)

def delayed (b : Due.Trial) (z : Due.Zone) (p : Cell × Cell) (e : Index) :=
  acrossRow (0,p) e &&
    !(decide (edgeEntry b.1.1.1.1 b.1.1.1.2.1 e.1 e.2 < Due.limit z.1 b.2))

def penalty (b : Due.Trial) (z : Due.Zone) (p : Cell × Cell) : ℚ :=
  if equalCity b.1.1.1.1 p.2 p.1 then 0
  else Measure.bill (b.1.1.1.1,b.1.1.1.2.2) (delayed b z p)

def internal (b : Due.Trial) (z : Due.Zone) (U : Cell) :=
  ((distinctCells b.1.1.1.1 (children b z)).map fun V => penalty b z (U,V)).sum

def demand (b : Due.Trial) (z : Due.Zone) :=
  (Measure.border b.1.1.1 z.2 - 2) +
    ((distinctCells b.1.1.1.1 (children b z)).map (internal b z)).sum

def margin (v : Vectors) (U : Cell) := max (Measure.border v U - 2 - 0.045) 0

def loss (b : Due.Trial) (z : Due.Zone) (Y : Cells) :=
  1.10 * demand b z + 0.55 * ((distinctCells b.1.1.1.1 Y).map (margin b.1.1.1)).sum

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {j : ℤ} {J : Finset ℤ} {A : ∀ j, Board L j}
  {K : Piece (n+1)} {b : Due.Trial} {z : Due.Zone} {U V : Cell} {Y : Cells}
  (ok : OldRows.Good W b.1) (sim : Due.Simulates d J h b.2)
  (hj : j ∈ J) (w : Due.Describes d j K z)


attribute [local irreducible] Due.limit Measure.bill Measure.border equalCity children
  distinctCells

include ok in
theorem border_eq (U : Cell) :
    (Measure.border b.1.1.1 U:ℝ) = cutSum x (members (n+1) U) := by
  rw [show b.1.1.1 = (n+1,b.1.1.1.2.1,b.1.1.1.2.2) by exact Prod.ext ok.count rfl]
  exact Measure.border_eq ok.mass _ _

include ok sim hj w

theorem delayed_iff (p : Cell × Cell) (u v : Fin (n+1)) (ne : u ≠ v) :
    delayed b z p (u.val,v.val) = true ↔
      s(u,v) ∈ betweenEdges (members (n+1) p.1) (members (n+1) p.2) \
        Price.low c (ceiling d j h) := by
  have valid : s(u,v) ∈ TSPGap.edgeFinset (n+1) := by simp [TSPGap.edgeFinset,ne]
  have cost : (edgeEntry (n+1) b.1.1.1.2.1 u.val v.val:ℝ) = c s(u,v) := by
    rw [←ok.cost,edgeVec_mk]
  simp only [delayed,ok.count,acrossRow,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    ←mem_members (i:=u),←mem_members (i:=v),Bool.not_eq_true',←Bool.not_eq_true,decide_eq_true_eq,
    mem_sdiff,mem_betweenEdges_pair,Price.low,mem_filter,valid,true_and]
  rw [←Rat.cast_lt (K:=ℝ),cost,←(sim _ hj _ w.1 s(u,v)).1]

theorem penalty_eq (U V : Cell) : (penalty b z (U,V):ℝ) =
    if members (n+1) V ≠ members (n+1) U then
      high c x (ceiling d j h) (members (n+1) U) (members (n+1) V) else 0 := by
  simp only [penalty,ok.count,apply_ite ((↑) : ℚ → ℝ),Rat.cast_zero]
  rw [ite_not]
  exact if_congr (equalCity_iff _ _ _) rfl (Measure.bill_eq ok.mass _ _ (delayed_iff ok sim hj w _))

theorem internal_eq (U : Cell) :
    (internal b z U : ℝ) =
      ∑ V ∈ (shores d j K).erase (members (n+1) U),
        high c x (ceiling d j h) (members (n+1) U) V := by
  rw [internal,ok.count,←filter_ne',sum_filter]
  exact Measure.distinct_sums _ (children_spec ok w) _ _ (fun V _ => penalty_eq ok sim hj w U V)

theorem demand_eq (Z : Located L j (ceiling d j h) K) (hh : h ∈ Set.Ioc 0 0.07204) :
    (demand b z : ℝ) = (Z.chart (window d j hh)).D := by
  change _ = (cutSum x (cities (shores d j K)) - 2) +
    ∑ U ∈ shores d j K, ∑ V ∈ (shores d j K).erase U, high c x (ceiling d j h) U V
  rw [demand,Rat.cast_add,Rat.cast_sub,border_eq ok,w.2,unite (Z.below (window d j hh)),
    Rat.cast_ofNat,ok.count]
  exact congrArg (_ + ·) (Measure.distinct_sums _ (children_spec ok w) _ _
    (fun U _ => internal_eq ok sim hj w U))

theorem loss_spec (hK : K ∈ (A j).pieces (ceiling d j h))
    (hh : h ∈ Set.Ioc 0 0.07204)
    (read : reads (n+1) Y = (A j).children (ceiling d j h) K) :
    (loss b z Y : ℝ) = (A j).loss (window d j hh) K := by
  have locate := (A j).locate hK
  have totals : (((distinctCells (n+1) Y).map (margin b.1.1.1)).sum : ℝ) =
      ∑ V ∈ (A j).children (ceiling d j h) K, max (PieceBudget.excess x V - 0.045) 0 := by
    refine Measure.distinct_sums Y read _ _ ?_
    intro V _
    rw [margin,Rat.cast_max,Rat.cast_sub,Rat.cast_sub,border_eq ok,PieceBudget.excess]
    norm_num
  rw [loss,Board.loss,dite_eq_left locate,Setting.loss,Rat.cast_add,Rat.cast_mul,
    Rat.cast_mul,demand_eq ok sim hj w locate hh,ok.count,totals]
  norm_num

end
end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.loss_spec
