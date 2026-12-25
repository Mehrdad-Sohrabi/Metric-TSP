import Reservations.SiteFarSettlement
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The reserved mate direction in the upper first row, §12 -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2500000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def upperPair (i : Fin L.m) : Prop := highSingle L i ∧ highLower L rx i = false ∧
    highSecond L i = false ∧ needsPair L i

def pairPortion (i : Fin L.m) (U : Piece (n+1)) :=
  if upperPair L rx i ∧ U = smallerEnd L i then max 0 (1-(L.trial i).z-shortLoss L i) else 0

def enabled (i : Fin L.m) (U : Piece (n+1)) := upperPair L rx i ∧ U = largerEnd L i

def pairCovered (C : ChildTrees D) : Prop := ∀ i, upperPair L rx i →
  ∃ e : ↥(C.tree (L.site i)), let A := C.adj (L.site i) e
    s(A.U,A.V) = s(smallerEnd L i,largerEnd L i) ∧
      pairPortion L rx i (smallerEnd L i) ≤ min 1 (lowAllMass A)

theorem pairPortion_bounds (i : Fin L.m) (U : Piece (n+1)) :
    0 ≤ pairPortion L rx i U ∧ pairPortion L rx i U ≤ 1 := by
  rw [pairPortion]
  split
  next h =>
    have hz := (show (0:ℝ) ≤ fH by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ fH)).trans h.1.1.1
    exact ⟨le_max_left ..,max_le zero_le_one (by linarith only [hz,shortLoss_nn L i])⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem pairPortion_link (i : Fin L.m) :
    pairPortion L rx i (smallerEnd L i) ≤ (L.site i).link (L.step i).U (L.step i).V := by
  have hn := (L.site i).link_nn hx (L.step i).U (L.step i).V
  rw [pairPortion]
  split
  · refine max_le hn ?_
    have hu := (L.localPlan (L.site i)).high_le hx (L.in_plan i)
      (show (L.step i).U ∈ (L.step i).ends from mem_insert_self _ _)
    have hv := (L.localPlan (L.site i)).high_le hx (L.in_plan i)
      (show (L.step i).V ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _))
    rw [shortLoss,high,Bands.Region.above,Bands.Region.mass,ite_eq_right (L.avail i).adj.ne]
    rw [Bands.Region.above,Bands.Region.mass,ite_eq_right (L.avail i).adj.ne] at hu hv
    change 1 - (1 - pairSum x (L.step i).U (L.step i).V - (L.trial i).b) - _ ≤ _
    linarith only [hu,hv]
  exact hn

end Reservations.Assembly
