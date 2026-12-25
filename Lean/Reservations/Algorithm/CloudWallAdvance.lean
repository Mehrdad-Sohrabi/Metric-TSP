import CloudWallBridge
import CloudJointMateSlab
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Apply the physical switching algorithm to the actual interleaving. -/
noncomputable section
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly.Discount.Cutoff Flex Flex.Measure SmallCut Cable Spokes
open Incidence Incidence.Plan Incidence.Plan.Interleaved
open scoped Classical
set_option maxHeartbeats 2350000
set_option maxRecDepth 13000
set_option quotPrecheck false

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {J : Finset ℤ} {h : ℝ} {hh : h ∈ Set.Ioc 0 0.07204}
  {A : ∀ j, Board L j} {E : List Entry} {b : Trial} {a : Entry}
  {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
  {Z : ℤ → Piece (n+1) → Labels (n+1)} {Y : Mate.Forest}
  {slab : Rows} {ord : List PairRow}

local notation "ℱ" => family J A hh hc hT
local notation "ℛ" => Quotient.cartRun J A hh hT W hc Z (Mate.cart J A hh W)
local notation "σ" => Assembly.Discount.Cutoff.sequence J A hh hc hT

theorem Stock.advances (stock : Stock J A hh E) (ok : OldRows.Good W b.1)
    (sim : Simulates d J h b.2) (_listed : Mate.Listed J A hh Y)
    (v : Assembly.Discount.Cutoff.Valid (ℱ) Z) (i : Fin (ℛ v).k)
    (assigned : Assigned J A hh hc hT a (σ i))
    (static : Records ((ℛ v).switches.N i).toFinset slab)
    {p : Fin (ℛ v).m → PairRow}
    (validRows : ValidRows (ℛ v).plan.a (ℛ v).plan.b (ℛ v).plan.U p)
    (order : ord = (descending (ℛ v).m (ℛ v).m).map p) (cur : Rows) :
    (ℛ v).switches.Advances i cur
      (pulse (n+1) E ord cur ((a,service b E a),slab)) := by
  have bridge : Bridge W J A hh (σ i).1.val (σ i).2.val E
      ((a,service b E a),slab) (ℛ v).switches i :=
    ⟨stock,assigned.leads,stock.prepared ok sim (σ i).1.property assigned.leads,rfl,rfl,
      on_time J A hh hc hT (σ i),static⟩
  refine bridge.moves ?_ validRows order cur
  intro u
  change u.val ∈ (treeJob (service b E a)).2.2 ↔
    u ∈ (ℛ v).extra.A ((ℛ v).switches.atTest i)
  rw [←SmallCut.mem_members,((ℛ v).agree i).1]
  exact Iff.of_eq (congrArg (fun C => u ∈ C) bridge.menu.treeJob_spec.2.2)
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Stock.advances
