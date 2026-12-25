import Reservations.CloudCycleScheduled
import Reservations.CloudCycleChecked
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact real semantics of the screened retention test -/
noncomputable section
namespace Reservations.Laminar.WallAudit.Checked
open Reservations.Laminar.WallAudit.Scheduled
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Laminar.HeadT1 Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 2300000
set_option maxRecDepth 8500

variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
  {d : Bands c x} (C : ChildTrees d) (M : d.Schedules hx)
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => d
local notation "𝕃" => M
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge 𝔇 hx

variable (en : Piece (n+1) → Prop) (m : Piece (n+1) → ℝ)
variable (loss : Piece (n+1) → Prop)

def due (D : Piece (n+1)) : Prop :=
  ∃ R : d.Region, R.P = D ∧ loss D ∧
    (ruleTwoRange (T:=K₀) 𝕟 C M hc ht R →
     commonAt (T:=K₀) (hx:=hx) 𝕟 C hc ht R (aboveKeep (fun _ => False) R.P))

local notation "Other" => pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht
local notation "Enabled" => enable hc hx C M ht en m
local notation "Picked" => pick hc hx C M ht en m
local notation "Rule" => Checked.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (due hc hx C M ht loss) Enabled Other Picked
local notation "Audit" => Checked.wall (T:=K₀) 𝕟 C 𝔼 𝕃 hc ht 𝕣 m loss
local notation "κ" => WallAudit.poles 𝕃

variable (P : d.Region)
local notation "E" => Grid.excess x P.P
local notation "Cell" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P

variable (K : Piece (n+1) → Prop)
local notation "𝕂" => aboveKeep K P.P

private theorem first_test (hr : 𝕣 ∉ P.P) :
    WallAudit.first (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 𝕂 P.P ↔
      RuleI 𝕟 C (portionAt (T:=K₀) C 𝔼 hc ht) 𝕣 𝕂 P.P := by
  unfold WallAudit.first RuleI
  rw [cutSum_splitPoint_lift _ _ hr,show 1 + (cutSum x P.P - 2) = cutSum x P.P - 1 by ring]

private theorem audit_cap (hr : 𝕣 ∉ P.P) (h : E ≤ 2) : cutSum x P.P ≤ 4 := by
  rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => hr (e ▸ mem_univ _))] at h
  linarith only [h]

theorem audit_region (hr : 𝕣 ∉ P.P) (he : 0 < cutSum x P.P - 2) :
    Audit K P.P ↔ Rule K P.P := by
  have flags := region_flags hc hx C M ht en m P hr he
  have first := first_test hc hx C ht P K hr
  have second := WallAudit.second_iff (T:=K₀) (hx:=hx) 𝕟 C hc ht P 𝕂
  have bare := WallAudit.second_iff (T:=K₀) (hx:=hx) 𝕟 C hc ht P (aboveKeep (fun _ => False) P.P)
  constructor
  · rintro ⟨hl,_,S,sel,common,t⟩
    have ep := Bands.Region.P_injective S.hR
    rw [ep] at common
    refine ⟨⟨P,rfl,hl,fun r => bare.mp (common (flags.2.1.mpr r))⟩,?_⟩
    rcases t with ⟨on,h⟩|⟨on,h⟩|⟨on,h⟩
    · rw [ep] at on
      exact .inl ⟨⟨P,rfl,flags.1.mp on⟩,first.mp h⟩
    · rw [ep] at on
      exact .inr (.inl ⟨⟨P,rfl,flags.1.mp on.1⟩,P,rfl,flags.2.1.mp on,second.mp h⟩)
    exact .inr (.inr ⟨S,(pole_flags hc hx C M ht en m P K hr he S).mp ⟨on,sel⟩,h⟩)
  obtain ⟨S,sel⟩ := WallAudit.selected_exists C 𝕃 P
  have ep := Bands.Region.P_injective S.hR
  rintro ⟨⟨Q,eq,hl,common⟩,h⟩
  have eqp := Bands.Region.P_injective eq
  subst Q
  refine ⟨hl,?_⟩
  have bare' (A : WallSplit C P.P) :
      (WallAudit.enabled (𝕣 ∉ P.P) (cutSum x P.P - 2) (κ A.R).card
        (decide (P.P ∉ (𝕃).removals)) (m P.P) 0).2.1 →
      WallAudit.second (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (aboveKeep (fun _ => False) P.P) P.P := by
    rw [Bands.Region.P_injective A.hR]
    exact fun on => bare.mpr (common (flags.2.1.mp on))
  rcases h with (⟨⟨R,e,on⟩,h⟩|⟨_,R,e,on,h⟩|⟨S',on,h⟩)
  · have eq := Bands.Region.P_injective e
    subst R
    refine ⟨audit_cap P hr on.1,S,sel,bare' S,.inl ⟨?_,first.mpr h⟩⟩
    rw [ep]
    exact flags.1.mpr on
  · have eq := Bands.Region.P_injective e
    subst R
    refine ⟨audit_cap P hr on.2.2.2.1.le,S,sel,bare' S,.inr (.inl ⟨?_,second.mpr h⟩)⟩
    rw [ep]
    exact flags.2.1.mpr on
  have g := (pole_flags hc hx C M ht en m P K hr he S').mpr on
  have bound := on.1.1
  rw [S'.hR] at bound
  exact ⟨audit_cap P hr bound,S',g.2,bare' S',.inr (.inr ⟨g.1,h⟩)⟩

theorem audit_equiv (D : Piece (n+1)) (hr : 𝕣 ∉ D) (he : 0 < cutSum x D - 2) :
    Audit K D ↔ Rule K D := by
  by_cases region : ∃ P : (𝔇).Region, P.P = D
  · obtain ⟨P,rfl⟩ := region
    exact audit_region hc hx C M ht en m loss P K hr he
  constructor
  · rintro ⟨_,_,S,_⟩
    exact (region ⟨_,S.hR⟩).elim
  rintro ⟨⟨R,e,_⟩,_⟩
  exact (region ⟨R,e⟩).elim

/-- The same family is retained at every nonnegative threshold. -/
theorem audit_retention (z : ℝ) (hz : 0 ≤ z) :
    procKeep x 𝕣 Audit z = procKeep x 𝕣 Rule z := by
  apply retProc_congr (fun _ => Iff.rfl)
  intro K D
  refine and_congr_right fun hr => and_congr_right fun h => ?_
  rw [cutSum_splitPoint_lift _ _ hr,Retention.threshold] at h
  exact audit_equiv hc hx C M ht en m loss K D hr (by linarith only [h,hz])

end Reservations.Laminar.WallAudit.Checked
#print axioms Reservations.Laminar.WallAudit.Checked.audit_retention
