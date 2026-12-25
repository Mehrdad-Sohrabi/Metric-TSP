import Reservations.ProposalExposure
import Reservations.ProposalSites
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Physical poles forced by a positive charge
For a small region not stopped by a common split, the only residual
case has two large children. Both the surviving and activated ledgers
use the actual normalized shares. The coefficient multiplying the
proposal score remains the printed K.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid HeadTripod HeadT1 HeadPole Column Exterior.Proposals
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 6000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ) (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "𝕄" => site_lossCell hn C L hc hK (T:=T) 𝕣 P
local notation "ℛ" => restricted hn C L hc hK (T:=T) 𝕣 en P
local notation "E" => Grid.excess x P.P
local notation "F" => Child.distribution E
local notation "δ" => freeDebt hn C L hc hK (T:=T) P + activeDebt hn C L hc hK (T:=T) m en a P


local notation "D" => actual hn C L hc hK (T:=T) en P
local notation "𝕦" => width hn C L hc hK (T:=T) 𝕣 P (Cell.live D)
local notation "𝕝" => amount hn C L hc hK (T:=T) 𝕣 P (Cell.live D)
local notation "𝕥" => Small.uncovered x P.P
local notation "𝕋" => Small.reserve x P.P

theorem positive_pair (hr : 𝕣 ∉ P.P) (he : E ≤ 0.24)
    (ha : ∀ U ∈ L.removals, 0 ≤ a U) (h : 0 < δ)
    (no : (D).NoSplit (edgeGraph (C.tree P))) :
    ∃ v w, v ≠ w ∧ (D).large = {v,w} := by
  obtain ⟨gap,_⟩ := outstanding hn C L hc hK (T:=T) en m a P hr he ha h
  have eq := actual_excess hn C L hc hK (T:=T) en P
  obtain ⟨v,w,hv,hw,_⟩ := (D).positive_remainder (child_connected C P) no
    (fun u _ => poleFee_nn P hx u) ((parent_excess_nn P hx).trans eq.ge) (eq.le.trans he)
    (by rw [eq]; exact gap)
  refine ⟨v,w,hv,?_⟩
  rw [hw]
  ext; simp

theorem measured_pair (hr : 𝕣 ∉ P.P) (he : E ≤ 0.24)
    (ha : ∀ U ∈ L.removals, 0 ≤ a U) (h : 0 < δ)
    (no : (D).NoSplit (edgeGraph (C.tree P))) {v w : Fin P.children.card}
    (hne : v ≠ w) (hpair : (D).large = {v,w}) :
    𝕦 v w ≤ 1/2 ∧ 0 < 𝕥 (P.kid v) (P.kid w) (𝕦 v w) ∧
      δ ≤ headCoeff * charge (P.P ∈ L.removals) E (a P.P) (𝕥 (P.kid v) (P.kid w) (𝕦 v w)) := by
  obtain ⟨gap,lim⟩ := outstanding hn C L hc hK (T:=T) en m a P hr he ha h
  have eq := actual_excess hn C L hc hK (T:=T) en P
  obtain ⟨v',w',hne',hp',hle,hde⟩ := (D).positive_remainder (child_connected C P) no
    (fun u _ => poleFee_nn P hx u) ((parent_excess_nn P hx).trans eq.ge) (eq.le.trans he)
    (by rw [eq]; exact gap)
  have hp : (v' = v ∧ w' = w) ∨ (v' = w ∧ w' = v) := by
    have hv : v' ∈ ({v,w} : Finset _) := by rw [← hpair,hp']; simp
    have hw : w' ∈ ({v,w} : Finset _) := by rw [← hpair,hp']; simp
    simp only [mem_insert,mem_singleton] at hv hw
    grind
  have re : (D).lesser v' w' = (D).lesser v w ∧
      (D).target (poleFee P) v' w' = (D).target (poleFee P) v w := by
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,rfl⟩
    constructor
    · exact sum_congr rfl fun _ _ => min_comm _ _
    rw [Cell.target,Cell.target,add_comm ((D).topDef _),add_comm (poleFee P _)]
  rw [re.1,eq] at hle
  rw [re.1,re.2,actual_target hn C L hc hK en P hr] at hde
  rw [actual_width hn C L hc hK en P hr]
  unfold Small.uncovered
  have heq : ex x P.P = E := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun h => hr (h ▸ mem_univ _))]
    exact rfl
  rw [heq]
  exact ⟨by linarith only [hle],by linarith only [gap,hde],lim _ (by linarith only [hde])⟩

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.positive_pair
#print axioms Reservations.Laminar.HeadSite.Access.measured_pair
