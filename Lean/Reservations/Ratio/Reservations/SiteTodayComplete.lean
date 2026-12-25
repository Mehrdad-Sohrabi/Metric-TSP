import Reservations.SiteTodayFamily
import Reservations.SpokeAcross
/-!
# Static payments at all scheduled pieces (§11, S3–S5)

All rows, cut labels, allowed sets, prices, removed and represented
counts are fixed by the contacts and the ordinary tree. A remaining
physical completion must interleave the ordinary steps and account
for the omissions. Its budget and added-label price follow here.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Spokes.PieceBudget Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {W : Realized L T}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
local notation "ℱ" => family J A hh hc hT
local notation "ℬ" => networks J A hh hc hT

theorem called (r : (ℱ).Index) : r.2.val ∈ (A r.1).due hh :=
  selects J A hh hc hT r.1 ▸ r.2.property

def row (r : (ℱ).Index) := Board.physical (called J A hh hc hT r)

theorem on_time (r : (ℱ).Index) :
    (ℬ).atTime r = (A r.1).instant hh r.2.val :=
  (bundle J A hh hc hT r.1).time r.2

theorem good (r : (ℱ).Index) : Reserve d r.1 h r.2.val ((ℱ).child r.1 r.2) :=
  (A r.1).valid hh hc (called J A hh hc hT r)

def repair (r : (ℱ).Index) := (good J A hh hc hT r).repair.choose

theorem test (r : (ℱ).Index) (a : Label n) (ha : a ∈ (row J A hh hc hT r).spokes) :
    a ∈ cutEdges ((ℱ).child r.1 r.2) ↔
      (row J A hh hc hT r).contact a = (row J A hh hc hT r).contact (row J A hh hc hT r).pin := by
  change a ∈ cutEdges ((A r.1).anchor hh r.2.val) ↔ _
  rw [Board.anchor,dite_eq_left (called J A hh hc hT r)]
  exact Board.pin_test (called J A hh hc hT r) ha

def forestEdges (J : Finset ℤ) (A : ∀ j, Board L j) {h : ℝ} (hh : h ∈ Set.Ioc 0 0.07204) :=
  ∑ j : ↥J, copies ((A j).data hh).forest (A j).label

theorem exact_spokes :
    cost (Windows.clipped d) (forestEdges J A hh) = (ℬ).forestPrice := by
  unfold forestEdges
  change ContactFamily.edgePrice (Windows.clipped d) _ = _
  rw [map_sum]
  unfold ContactFamily.Networks.forestPrice
  refine sum_congr rfl fun j _ => ?_
  change cost _ _ = Windows.floorPrice d j *
    ∑ e ∈ (bundle J A hh hc hT j).net.forest, (1+(bundle J A hh hc hT j).net.premium e)
  rw [cost_copies,(bundle J A hh hc hT j).forest,mul_sum]
  exact sum_congr rfl fun e he => by
    rw [(bundle J A hh hc hT j).premium]
    exact (A j).exact_price (mem_filter.mp (((A j).data hh).kruskal.sub he)).1

variable {m k : ℕ} {Q : Plan n m} {E : Interleaved Q k}

theorem priced {M : MultilevelSchedule E} (e : Fin k ≃ (ℱ).Index)
    (same : (ℱ).Matches M e) (i : Fin k)
    (matchRow : M.row i = row J A hh hc hT (e i))
    (tested : E.U (M.atTest i) = E.A (M.atTest i))
    (all : E.S (M.atTest i) = betweenEdges (E.A (M.atTest i)) (E.B (M.atTest i)))
    (edge : E.edge (M.atTest i) = repair J A hh hc hT (e i)) :
    M.Budget x (Windows.clipped d) i ((ℱ).units e i) ((ℱ).widthsAt e i) ((ℬ).atTime (e i)) := by
  have pay := good J A hh hc hT (e i)
  have timing := Board.trigger (called J A hh hc hT (e i))
  rw [on_time]
  obtain ⟨left,right⟩ := same i
  refine ⟨tested,?_,all,?_,?_,hh.2,timing.1,timing.2.1.le,Windows.floor_pos d _,?_,?_⟩
  · rw [left,right]
    exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  · rw [Interleaved.forbidden,all,tested,left,right]
    exact pay.misses
  · rw [left];exact pay.small
  · rw [edge];exact pay.repair.choose_spec.2.2
  intro a ha
  rw [matchRow] at ha
  exact Board.window_price (A:=A (e i).1) (hh:=hh) (K:=(e i).2.val) ha

/-- All remaining fields concern the actual interleaving and recovered
costs. There are no external requirements on a network, selected piece,
contact bound, side charge, switch time or price. -/
structure Reattachment (W : Realized L T) (Y : ℤ → Piece n → Labels n)
    (released : ℝ) where
  m : ℕ
  k : ℕ
  plan : Plan n m
  extra : Interleaved plan k
  switches : MultilevelSchedule extra
  e : Fin k ≃ (ℱ).Index
  rows : ∀ i, switches.row i = row J A hh hc hT (e i)
  sides : (ℱ).Matches switches e
  tested : ∀ i, extra.U (switches.atTest i) = extra.A (switches.atTest i)
  allowed : ∀ i, extra.S (switches.atTest i) =
    betweenEdges (extra.A (switches.atTest i)) (extra.B (switches.atTest i))
  reserve : ∀ i, extra.edge (switches.atTest i) = repair J A hh hc hT (e i)
  restore : switches.Restoration
  omitted : Edges n
  complete : beforeRepairs extra + omitted = (ℱ).edited Y + forestEdges J A hh
  recovered : (ℬ).reductions ≤ cost (Windows.clipped d) omitted +
    ordinarySavings plan x (Windows.clipped d) - ordinarySavings W.plan x (Windows.clipped d) + released

variable {J A hh hc hT} {Y : ℤ → Piece n → Labels n} {released : ℝ}
def Reattachment.completePlan (R : Reattachment J A hh hc hT W Y released) :
    ContactFamily.Completion W (family J A hh hc hT) Y released where
  m := R.m
  k := R.k
  plan := R.plan
  extra := R.extra
  switches := R.switches
  B := networks J A hh hc hT
  e := R.e
  added := forestEdges J A hh
  omitted := R.omitted
  agree := R.sides
  price := fun i => priced J A hh hc hT R.e R.sides i (R.rows i)
    (R.tested i) (R.allowed i) (R.reserve i)
  restore := R.restore
  complete := R.complete
  added_le := (exact_spokes J A hh hc hT).le
  recovered := R.recovered

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.priced
#print axioms Reservations.Assembly.Discount.Cutoff.Reattachment.completePlan
