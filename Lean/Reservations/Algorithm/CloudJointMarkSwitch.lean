import CloudJointMarkerBuild
import CloudJointPortSpec
import Reservations.CloudAchievedMarker
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The marker machine uses the same orientation as the priced plan -/
noncomputable section
namespace Reservations.Paper.Cable.MarkerBuild
open MetricTSP TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly.Discount.Cutoff
open Incidence Incidence.Plan Attachments Attachments.Connectors Ranked Marker.Lifted
open Flex
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

variable {m n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Selection W} {code : ℤ ↪ ℕ} {C : Context}
  {j : Fin B.sites.card} {p : Fin B.sites.card → Event}
  {old : Fin L.m → Past} (full : ∀ R, (L.localPlan R).Full)

def group (B : Selection W) : Batch W := ⟨B.sites,B.inc⟩

structure Input (B : Selection W) (code : ℤ ↪ ℕ)
    (C : Context) (p : Fin B.sites.card → Event) (old : Fin L.m → Past) : Prop where
  count : C.1.1 = n+1
  cost : edgeVec (n+1) C.1.2.1 = c
  core : Copies B.primary C.2.1
  events : C.2.2.2 = (List.finRange B.sites.card).map p
  pins : ∀ j, Pins.Spec (group B) code ∅ j (p j).1
  removed : ∀ j, Names (B.displaced j) (p j).2.1
  level : ∀ j, (p j).2.2 = Orient.Timed.bandNum L (B.pick j)
  past : C.2.2.1 = (List.finRange L.m).map old
  levels : ∀ i, (old i).1 = Orient.Timed.bandNum L i
  mates : ∀ i, Names (W.plan.a i) (old i).2.1
  links : ∀ i, Names (W.plan.b i) (old i).2.2

theorem listed {α : Type} {k : ℕ} {rows : Fin m → α} {l : List α}
    {S : Finset (Fin m)} {f : Fin m → Label k}
    (eq : l = (List.finRange m).map rows) (pred : α → Bool) (get : α → Index)
    (yes : ∀ j, pred (rows j) = true ↔ j ∈ S)
    (ok : ∀ j, Names (f j) (get (rows j))) :
    Copies (copies S f) ((l.filter pred).map get) := by
  let z := (List.finRange m).filter (pred ∘ rows)
  have same : S = z.toFinset := by ext j; simp [z,yes j]
  have nd : z.Nodup := (List.nodup_finRange m).filter _
  have val : S.val = (z : Multiset (Fin m)) := by
    rw [same,List.toFinset_val,List.dedup_eq_self.mpr nd]
  rw [copies,val,eq,List.filter_map]
  have gen (L : List (Fin m)) : Copies ((L : Multiset (Fin m)).map f) ((L.map rows).map get) := by
    induction L with
    | nil => exact .nil
    | cons j l ih => exact .add (ok j) ih
  exact gen z

namespace Input
variable (ok : Input B code C p old)

local notation "age" => Orient.Timed.bandNum L
local notation "basis" => B.family full
local notation "F" => Switch.reversals B full

include ok

theorem frame_spec (j : Fin B.sites.card) :
    Copies ((basis).lowerFrame age W.plan.b j) (frame C (p j)) := by
  have prior (l) : decide ((p l).1.1.2.1 < (p j).1.1.2.1) = true ↔
      l ∈ univ.filter fun l => B.pick l < B.pick j := by
    simp only [decide_eq_true_eq,(ok.pins l).rank,(ok.pins j).rank,
      mem_filter,mem_univ,true_and]
    rfl
  have below (i) : decide ((old i).1 < (p j).2.2) = true ↔
      i ∈ univ.filter fun i => age i < age (B.pick j) := by
    simp [ok.level,ok.levels]
  have labels := listed ok.events (fun e => decide (e.1.1.2.1 < (p j).1.1.2.1))
    (·.2.1) prior ok.removed
  have a := listed ok.past (fun z => decide (z.1 < (p j).2.2)) (·.2.1) below ok.mates
  have b := listed ok.past (fun z => decide (z.1 < (p j).2.2)) (·.2.2) below ok.links
  have pair : Copies {(basis).pair j} [(p j).1.2.2.1.1] := .add (ok.pins j).mate .nil
  have keep : Copies {(basis).keepOn j} [Pins.winnerEdge (Pins.rhs (p j).1)] :=
    .add ((ok.pins j).rightLink full) .nil
  exact ((((ok.core.append labels).append a).append b).append pair).append keep

theorem changes (j : Fin B.sites.card) : rotated C (p j) = true ↔ B.pick j ∈ F := by
  have left := (ok.pins j).left
  have mark := Pins.marked_spec left (mem_insert_self ..)
  have eq := Crossing.check_spec (D:=basis) age W.plan.b j (ok.frame_spec full j)
    ((ok.pins j).leftLink full) (ok.removed j) mark
  rw [rotated,ok.count,Bool.not_eq_true',←Bool.not_eq_true,eq]
  rw [Switch.reversals,mem_image]
  constructor
  · exact fun no => ⟨j,mem_filter.mpr ⟨mem_univ _,no⟩,rfl⟩
  rintro ⟨l,hl,h⟩
  exact (B.reverse.injective h) ▸ (mem_filter.mp hl).2

end Input
end Reservations.Paper.Cable.MarkerBuild
#print axioms Reservations.Paper.Cable.MarkerBuild.Input.changes
