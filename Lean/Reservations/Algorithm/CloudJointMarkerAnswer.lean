import CloudJointMarkerTime
import Reservations.CloudAchievedMarker
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A polynomial marker decision and the quoted price -/
noncomputable section
namespace Reservations.Paper.Cable.MarkerPass
open Finset TSPGap RecursiveTSP.Pricing Incidence Incidence.Plan
open Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
variable {n M m k : ℕ} {P : Plan n M} {D : SiteData P m k}
  {pos rk : (Fin k → Action) → Fin k → ℕ}
  {b : Program} {s : History}

theorem decide_family (F : FamilyR n m k) (own : F.OwnFixed) (a : Fin k → Action)
    (ha : ∀ i, a i = F.visible a i) : (F.orders a).decisions (F.KC a) := by
  intro i
  have hh := ha i
  have cnt : crossings ((F.tests a).U i) ((F.orders a).exterior (F.KC a)) =
      crossings ((F.tests a).U i) (F.outside a i) := by
    rw [F.exterior_split a i,Connectors.Family.crossings_add,
      Connectors.Family.crossings_single (own a i),add_zero]
  rw [cnt,F.earlier_eq a i,F.sides a i]
  simp only [F.active]
  unfold FamilyR.visible choice at hh
  by_cases l : Even (crossings (F.U i) (F.outside a i) + F.earlierCount a i (F.U i))
  · by_cases r : Even (crossings (F.V i) (F.outside a i) + F.earlierCount a i (F.V i))
    · simp [l,r] at hh
      simp [hh,l]
    simp [l,r] at hh
    simpa [hh] using Nat.not_even_iff_odd.mp r
  simp [l] at hh
  simpa [hh] using Nat.not_even_iff_odd.mp l


theorem verified (V : SiteValidTimed D pos rk) (ok : Inputs D b) :
    let ans := run b
    let a := read k ans.1
    ans.1.length = k ∧ Copies (copies univ (V.family.KC a)) ans.2 ∧
      (V.orders a).decisions (V.family.KC a) := by
  let ask := fun q : Program × History => check (prepare (build q) q.2)
  let history := compute (fun p : Program => p.2.length) ask b
  have size : history.length = k := (length_history ask b _).trans ok.count
  refine ⟨size,ok.kept V history,decide_family V.family V.family_own (read k history) ?_⟩
  intro i
  exact prefix_fixed ask b V.family.visible V.family_causal (ok.probe V) b.2.length i
    (by rw [ok.count];exact i.isLt)

end Reservations.Paper.Cable.MarkerPass

namespace Reservations.Manuscript.Sparse.Shore.MarkerInput
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Marker Paper.Cable
set_option maxHeartbeats 1200000
set_option maxRecDepth 9800

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ}
  (M : MarkerInput W pay) (hT : Bands.Greedy L.priorityKey T)
  (full : ∀ R, (L.localPlan R).Full) {b : MarkerPass.Program}

local notation "B" => M.pick.selection
local notation "F" => Lifted.Switch.reversals (B) full
local notation "cut" => And.right (And.right (M.pick.reversal_spec hT full M.fit))
local notation "V" => Orient.Timed.valid (B) full (F) (cut)

theorem machine (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (P : Prices W pay) (ok : MarkerPass.Inputs (Orient.layout (B) full (F)) b) :
    let ans := MarkerPass.run b
    let a := Paper.Cable.read M.A.card ans.1
    ans.1.length = M.A.card ∧ Copies (copies univ ((V).family.KC a)) ans.2 ∧
      ((V).orders a).decisions ((V).family.KC a) ∧
      TourAt c (M.quote hT full a) ∧ M.quote hT full a ≤ markerCost W pay := by
  obtain ⟨len,matchRows,dec⟩ := MarkerPass.verified (V) ok
  exact ⟨len,matchRows,dec,M.correct hT full hc hn unit P _ dec⟩

end Reservations.Manuscript.Sparse.Shore.MarkerInput
#print axioms Reservations.Paper.Cable.MarkerPass.verified
#print axioms Reservations.Paper.Cable.MarkerPass.run_poly
#print axioms Reservations.Manuscript.Sparse.Shore.MarkerInput.machine
