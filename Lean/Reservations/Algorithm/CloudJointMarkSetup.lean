import CloudJointMarkProgram
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Ordinary rows for the marker candidate -/
noncomputable section
namespace Reservations.Paper.Cable.MarkerBuild
open MetricTSP TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly.Discount.Cutoff
open Incidence Incidence.Plan Attachments Attachments.Connectors Ranked Marker.Lifted
open Flex ChoicesAt
set_option maxHeartbeats 1680000
set_option maxRecDepth 10500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Selection W} {code : ℤ ↪ ℕ} {b : MarkerBuild.Setup}
  {p : Fin B.sites.card → Event} {old : Fin L.m → Past}
  {r : Fin B.sitesᶜ.card → Rest} (full : ∀ R, (L.localPlan R).Full)
local notation "F" => Switch.reversals B full
local notation "D" => Orient.layout B full (F)
local notation "P" => Rotation.plan W (F)

structure RowsAt (B : Selection W) (code : ℤ ↪ ℕ) (b : MarkerBuild.Setup)
    (p : Fin B.sites.card → Event) (old : Fin L.m → Past)
    (r : Fin B.sitesᶜ.card → Rest) : Prop where
  data : Input B code b.1 p old
  list : b.2 = (descending B.sitesᶜ.card B.sitesᶜ.card).map r
  index : ∀ j, (r j).1.1 = j.val
  link : ∀ j, Names (W.plan.a (B.keep j)) (r j).2.2.1
  mate : ∀ j, Names (W.plan.b (B.keep j)) (r j).2.2.2
  alt : ∀ j, Names (W.plan.alt (B.keep j)) (r j).1.2.1
  left : ∀ j, Side (L.U (B.keep j)) (r j).2.1
  principal : ∀ j, Side (L.C (B.keep j)) (r j).1.2.2

theorem no_flip (M : Selection W) (j : Fin M.sitesᶜ.card) : M.keep j ∉ Switch.reversals M full := by
  intro hit
  obtain ⟨k,_,eq⟩ := mem_image.mp hit
  exact M.apart j k eq.symm

namespace RowsAt
variable (ok : RowsAt B code b p old r)
include ok

theorem ready : MarkerPass.Inputs (D) (program b) := by
  refine ⟨ok.data.core,⟨fun j => (r j).2,?_,?_⟩,
    fun j => entry b.1 (p j),ok.data.effective full,ok.data.removed,?_⟩
  · change ValidRows (fun j => W.plan.a (B.keep j)) (fun j => (P).b (B.keep j))
      (fun j => (P).U (B.keep j)) _
    refine ⟨fun j => ?_,ok.link,fun j => ?_⟩
    · rw [(Orient.unchanged W (no_flip full B j)).1]
      exact ok.left j
    rw [(Orient.unchanged W (no_flip full B j)).2.2.1]
    exact ok.mate j
  · simp only [program,ok.list,List.map_map,Function.comp_def]
  simp only [program,ok.data.events,List.map_map,Function.comp_def]

theorem tests : Static (D) c (MarkerBuild.menu b) := by
  refine ⟨⟨fun j => site b.1 (p j),?_,ok.data.labels full⟩,
    fun j => MarkerBuild.ordinary (Receipt.tariff b.1.1) (r j),?_,?_⟩
  · simp only [MarkerBuild.menu,ok.data.events,List.map_map,Function.comp_def]
  · simp only [MarkerBuild.menu,ok.list,descending_reverse,List.map_map,Function.comp_def]
  intro j
  have valid : Receipt.Tariff c (Receipt.tariff b.1.1) := by
    change Receipt.Tariff c (Receipt.tariff (b.1.1.1,b.1.1.2.1,b.1.1.2.2))
    rw [ok.data.count]
    exact Receipt.from_vectors ok.data.cost
  have known := Orient.unchanged W (no_flip full B j)
  have tests : (P).S (B.keep j) = betweenEdges (L.U (B.keep j)) (L.C (B.keep j)) := by
    simp only [Rotation.plan,ite_eq_right (no_flip full B j),W.allowed]
  refine ⟨ok.index j,ok.link j,?_⟩
  change Good (cheaper c ((P).b (B.keep j)) ((P).alt (B.keep j)))
      ((P).U (B.keep j)) ((P).S (B.keep j)) _ ∧
    Good (cheaper c (W.plan.a (B.keep j)) ((P).alt (B.keep j)))
      ((P).U (B.keep j)) ((P).S (B.keep j)) _
  rw [known.1,known.2.2.1,known.2.2.2,tests]
  have marks := Receipt.pairs_spec (ok.left j) (ok.principal j)
  exact ⟨⟨Receipt.compare_spec valid (ok.mate j) (ok.alt j),ok.left j,marks⟩,
    ⟨Receipt.compare_spec valid (ok.link j) (ok.alt j),ok.left j,marks⟩⟩

end RowsAt
end Reservations.Paper.Cable.MarkerBuild
#print axioms Reservations.Paper.Cable.MarkerBuild.RowsAt.ready
#print axioms Reservations.Paper.Cable.MarkerBuild.RowsAt.tests
