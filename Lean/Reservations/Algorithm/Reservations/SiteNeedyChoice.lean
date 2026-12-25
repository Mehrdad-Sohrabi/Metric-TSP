import Reservations.SiteSinglePrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The physical low directions on unassigned members
An available final contact at a primary positive-deficit site is used
in both directions. The pair is kept when at most one ordinary or
farthest attachment has been prescribed.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1650000
set_option maxRecDepth 4600
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (i : Fin L.m)

def unassigned (U : Piece (n+1)) :=
  (L.localPlan (L.site i)).hasLow (L.step i) U = false

def needy (U : Piece (n+1)) := U ∈ (L.step i).ends ∧ unassigned L i U ∧
  cutSum x U - 2 ≤ (y:ℝ)

def missingAt (U : Piece (n+1)) :=
  if U = L.U i then shortLoss L i else farLoss (L.site i) (L.step i)

theorem missingAt_nn (U : Piece (n+1)) : 0 ≤ missingAt L i U := by
  rw [missingAt]
  split
  · exact shortLoss_nn L i
  exact farLoss_nn L i

def openPrimary := L.Principal i ∧ 0 < (L.localPlan (L.site i)).D

def eligibleEnd (U : Piece (n+1)) := lowOpen L i ∧ openPrimary L i ∧ needy L i U ∧
  missingAt L i U ≤ (theta:ℝ)

def offersFinal (U : Piece (n+1)) := ∃ v ∈ (L.localPlan (L.site i)).final,
  (L.site i).graph.Adj U v ∧ 1 - (fH:ℝ) - missingAt L i U ≤ (L.site i).link U v

def freeOutput (U : Piece (n+1)) :=
  if eligibleEnd L i U ∧ offersFinal L i U then 1 - (fH:ℝ) - missingAt L i U else 0

theorem freeOutput_bounds (U : Piece (n+1)) :
    0 ≤ freeOutput L i U ∧ freeOutput L i U ≤ 1 := by
  rw [freeOutput]
  split
  next h =>
    have ht := h.1.2.2.2
    constructor <;> linarith only [ht,missingAt_nn L i U,
      show (fH:ℝ)+(Column.theta:ℝ) ≤ 1 by norm_num [fH,Column.theta],
      show (0:ℝ) ≤ fH by norm_num [fH]]
  exact ⟨le_rfl,zero_le_one⟩

theorem freeOutput_contact {U : Piece (n+1)} (h : 0 < freeOutput L i U) :
    eligibleEnd L i U ∧ offersFinal L i U := by
  rw [freeOutput] at h
  split at h
  · assumption
  exact (lt_irrefl _ h).elim

def keepMate := ∃ U ∈ (L.step i).ends, unassigned L i U ∧ freeOutput L i U = 0

def mateMass := max 0 (1-(L.trial i).z-shortLoss L i)

def mateEligible (rx : RationalData x) (U : Piece (n+1)) :=
  lowOpen L i ∧ keepMate L i ∧ U ∈ (L.step i).ends ∧
    (cutSum x U - 2 ≤ (y:ℝ) ∨ (lowMixed L rx i = true ∧ unassigned L i U))

def supplement (rx : RationalData x) : ExtraAttachments L :=
  ⟨freeOutput L,freeOutput L,fun j U => if mateEligible L j rx U then mateMass L j else 0⟩

theorem mateMass_bounds : 0 ≤ mateMass L i ∧
    mateMass L i ≤ min 1 ((L.site i).link (L.U i) (L.V i)) := by
  have hp := (L.localPlan (L.site i)).high_le hx (L.in_plan i)
    (show (L.step i).U ∈ (L.step i).ends from mem_insert_self _ _)
  have hq := (L.localPlan (L.site i)).high_le hx (L.in_plan i)
    (show (L.step i).V ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _))
  have hn := (L.site i).link_nn hx (L.step i).U (L.step i).V
  refine ⟨le_max_left ..,le_min (max_le zero_le_one ?_) (max_le hn ?_)⟩
  · linarith only [shortLoss_nn L i,(L.valid i).2.2.2,show (0:ℝ) ≤ f by norm_num [f]]
  rw [shortLoss,high,Bands.Region.above,Bands.Region.mass,ite_eq_right (L.avail i).adj.ne]
  rw [Bands.Region.above,Bands.Region.mass,ite_eq_right (L.avail i).adj.ne] at hp hq
  change 1-(1-pairSum x (L.step i).U (L.step i).V-(L.trial i).b)-_ ≤
    (L.site i).link (L.step i).U (L.step i).V
  linarith only [hp,hq]

theorem supplement_mate {rx : RationalData x} {U : Piece (n+1)}
    (h : 0 < (supplement L rx).mate i U) : mateEligible L i rx U := by
  simp only [supplement] at h
  split at h
  · assumption
  exact (lt_irrefl _ h).elim

theorem sparse {rx : RationalData x} {U : Piece (n+1)}
    (h : 0 < (supplement L rx).mate i U) : lowOpen L i ∧ keepMate L i ∧ U ∈ (L.step i).ends :=
  ⟨(supplement_mate L i h).1,(supplement_mate L i h).2.1,(supplement_mate L i h).2.2.1⟩

variable {L i} {rx : RationalData x} {a : Fin L.m → ℝ}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

theorem unassigned_zero (hq : LowDirections L rx q) (hz : (L.trial i).z < (k0:ℝ))
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) (hh : unassigned L i U) : q i U = 0 := by
  rcases ((hq i).2 hz).1 U hu with h|⟨V,hV,_⟩
  · exact h.1
  have hv : (L.localPlan (L.site i)).hasLow (L.step i) U = true :=
    decide_eq_true ⟨V,hV⟩
  exact (Bool.false_ne_true (hh.symm.trans hv)).elim

theorem unassigned_in (hq : LowDirections L rx q) (hz : (L.trial i).z < (k0:ℝ))
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) (hh : unassigned L i U) :
    (𝒵).incoming i U = 0 := by
  obtain ⟨hn,hb⟩ := (𝒵).incoming_bounds i U
  rw [low_pool_eq _ _ _ _ _ hz,unassigned_zero hq hz hu hh,max_self] at hb
  exact le_antisymm hb hn

theorem unassigned_out (H : (𝒵).Selection) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : lowOpen L i)
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) (hh : unassigned L i U) :
    H.outgoing i U = 0 :=
  H.outgoing_zero i U ((low_pool_eq _ _ _ _ _ hi.1 _).trans (unassigned_zero hq hi.1 hu hh))
    (outside_witness_zero hw (ExtraAttachments.lowOpen_off hi))
end Reservations.Assembly
