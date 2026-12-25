import CloudJointMateTime
import CloudJointReceiptTime
import CloudJointTariff
import CloudWallCallsTime
import CloudWallCart
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Filter the exact quotient cart by represented sites, preserving
the original order for instructions and the reverse order for parity. -/

namespace Reservations.Paper.Cable.Mate.Post
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
open Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2250000
set_option maxRecDepth 12000
set_option quotPrecheck false

def unused (Y : Forest) (o : Order) := !((Y.map fun z => z.2.1).contains o.1.1.1.1)

def purchases (a : OldRows.Program) (Y : Forest) :=
  (Mate.all a Y).filter (unused Y)

def pair (o : Order) : PairRow :=
  (unmask o.2.1,o.1.2.2.1,o.2.2.2.2.1)

def ordinary (a : OldRows.Program) (Y : Forest) :=
  ((purchases a Y).map pair).reverse

noncomputable section
open scoped Classical
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {Y : Forest} {es : Rows}
  {b : Due.Trial} {E agenda : List Due.Entry}
  {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
  {Z : ℤ → Piece (n+1) → Labels (n+1)}


attribute [local irreducible] Mate.all used cart unmask

theorem unused_iff (listed : Listed J A hh Y) {o : Order}
    (site : OldRows.At W (OldRows.code L) i o.1) :
    unused Y o = true ↔ i ∉ used J A hh := by
  rw [unused,Bool.not_eq_true',←Bool.not_eq_true,List.contains_iff_mem,site.rank]
  refine not_congr ?_
  rw [List.mem_map,used,mem_biUnion]
  constructor
  · rintro ⟨a,ha,eq⟩
    obtain ⟨j,hj,_,f,hf,hi,_⟩ := listed.sound _ ha
    exact ⟨j,hj,mem_image.mpr ⟨f,hf,Fin.ext (hi.trans eq)⟩⟩
  rintro ⟨j,hj,hi⟩
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
  obtain ⟨a,ha,_,eq,_⟩ := listed.complete _ hj _ hf
  exact ⟨a,ha,eq.symm⟩

structure AtPlan (P : Plan n m) (j : Fin m) (o : Order) : Prop where
  left : Side (P.U j) (pair o).1
  mate : Names (P.a j) (pair o).2.1
  link : Names (P.b j) (pair o).2.2
  swap : Names (P.alt j) o.2.2.2.2.2.1
  center : Side (P.C j) (unmask o.2.2.2.1)
  allowed : P.S j = betweenEdges (P.U j) (P.C j)

def Sales (P : Plan n m) (O : List Order) :=
  ∃ g : Fin m → Order, O = (List.finRange m).map g ∧ ∀ i, AtPlan P i (g i)

local notation "ℱ" => family J A hh hc hT
local notation "ℛ" => Quotient.cartRun J A hh hT W hc Z (cart J A hh W)

theorem sales (ok : OldRows.Good W a) (listed : Listed J A hh Y)
    {v : Assembly.Discount.Cutoff.Valid (ℱ) Z} :
    Sales (ℛ v).plan (purchases a Y) := by
  obtain ⟨g,eq,fit⟩ := all_spec ok listed
  have hp : ∀ i, (unused Y ∘ g) i = true ↔ i ∉ used J A hh := fun i =>
    unused_iff listed (fit i).site
  refine ⟨fun i => g (original J A hh i),?_,?_⟩
  · rw [purchases,eq,List.filter_map,OldRows.filtered hp,List.map_map]
    rfl
  intro i
  let j := original J A hh i
  let D := (cart J A hh W).take j
  have p := (fit j).slot
  refine ⟨?_,?_,p.link,p.swap,?_,rfl⟩
  · change Side D.U (unmask (g j).2.1)
    rw [p.first]
    exact unmask_spec _
  · change Names D.mate (g j).1.2.2.1
    rw [p.mate]
    exact (fit j).site.link
  change Side D.C (unmask (g j).2.2.2.1)
  rw [p.principal]
  exact unmask_spec _

theorem ordinary_spec (ok : OldRows.Good W a) (listed : Listed J A hh Y)
    {v : Assembly.Discount.Cutoff.Valid (ℱ) Z} :
    ∃ p, ValidRows (ℛ v).plan.a (ℛ v).plan.b (ℛ v).plan.U p ∧
      ordinary a Y = (descending (ℛ v).m (ℛ v).m).map p := by
  obtain ⟨g,eq,fit⟩ := sales (v:=v) ok listed
  refine ⟨pair ∘ g,⟨fun i => (fit i).left,fun i => (fit i).mate,fun i => (fit i).link⟩,?_⟩
  rw [ordinary,eq,List.map_map,←MarkerBuild.descending_reverse,List.reverse_reverse]
end
end Reservations.Paper.Cable.Mate.Post
#print axioms Reservations.Paper.Cable.Mate.Post.ordinary_spec
