import Reservations.CloudCycleFlags
import Reservations.WallGate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The retention comparisons for an arbitrary removal schedule -/
noncomputable section
namespace Reservations.Laminar.WallAudit.Scheduled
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
/-- The gate and path predicates of WallGate with an explicit schedule. -/
def allowed (P : d.Region) : Prop :=
  Grid.excess x P.P ≤ 2 ∧
    (2 ≤ (actual 𝕟 C M hc ht (T:=K₀) en P).large.card ∨ 0.4 ≤ Grid.excess x P.P) ∧
    (P.P ∈ M.removals → Grid.excess x P.P < 0.24 ∧ 3 * Grid.excess x P.P ≤ m P.P)

def enable : RetRule (n+1) :=
  fun _ U => ∃ R : d.Region, R.P = U ∧ allowed hc hx C M ht en m R

def pick (_ : Piece (n+1) → Prop) (R : d.Region) (u v : Fin R.children.card) : Prop :=
  allowed hc hx C M ht en m R ∧
    ((R.P ∈ M.removals ∨ Grid.excess x R.P < 0.093) ∨
      ((Column.y:ℝ) < Grid.excess x R.P ∧ Grid.excess x R.P < 0.4)) ∧
    ∃ w, u ≠ w ∧ (actual 𝕟 C M hc ht (T:=K₀) en R).large = {u,w} ∧
      ((edgeGraph (C.tree R)).deleteEdges {s(u,v)}).Reachable v w

local notation "Other" => pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht
local notation "Enabled" => enable hc hx C M ht en m
local notation "Picked" => pick hc hx C M ht en m
local notation "Rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 Enabled Other Picked
local notation "Audit" => WallAudit.wall (T:=K₀) 𝕟 C 𝔼 𝕃 hc ht 𝕣 m
local notation "κ" => WallAudit.poles 𝕃

variable (P : d.Region)
local notation "E" => Grid.excess x P.P
local notation "Cell" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P

theorem audit_poles : (Cell).large = κ P := by
  unfold actual
  split <;> rfl

theorem region_flags (hr : 𝕣 ∉ P.P) (he : 0 < cutSum x P.P - 2) :
    let a := WallAudit.enabled (𝕣 ∉ P.P) (cutSum x P.P - 2) (κ P).card
      (decide (P.P ∉ (𝕃).removals)) (m P.P) 0
    (a.1 ↔ allowed hc hx C M ht en m P) ∧
    (a.2.1 ↔ ruleTwoRange (T:=K₀) 𝕟 C 𝕃 hc ht P) ∧
    (a.2.2 ↔ allowed hc hx C M ht en m P ∧ (κ P).card = 2 ∧
      ((P.P ∈ (𝕃).removals ∨ E < 0.093) ∨ ((Column.y:ℝ) < E ∧ E < 0.4))) := by
  have ex : E = cutSum x P.P - 2 := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => hr (e ▸ mem_univ _))]
  simp only [allowed,ruleTwoRange,audit_poles,ex]
  exact WallAudit.flags (removed := P.P ∈ (𝕃).removals) hr he (κ P).card (m P.P) rfl

variable (K : Piece (n+1) → Prop)
local notation "𝕂" => aboveKeep K P.P

theorem pole_flags (hr : 𝕣 ∉ P.P) (he : 0 < cutSum x P.P - 2)
    (S : WallSplit C P.P) :
    let a := WallAudit.enabled (𝕣 ∉ P.P) (cutSum x P.P - 2) (κ S.R).card
      (decide (P.P ∉ (𝕃).removals)) (m P.P) 0
    a.2.2 ∧ WallAudit.selected C 𝕃 S ↔ Picked 𝕂 S.R S.a S.a' := by
  obtain ⟨R,e,u,v,_,_⟩ := S
  have ep := Bands.Region.P_injective e
  subst R
  dsimp only [WallAudit.selected,pick]
  rw [(region_flags hc hx C M ht en m P hr he).2.2,audit_poles]
  constructor
  · rintro ⟨⟨h,k,interval⟩,p⟩
    exact ⟨h,interval,p k⟩
  rintro ⟨h,interval,w,ne,eq,path⟩
  exact ⟨⟨h,card_eq_two.mpr ⟨u,w,ne,eq⟩,interval⟩,fun _ => ⟨w,ne,eq,path⟩⟩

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
  constructor
  · rintro ⟨_,S,sel,t⟩
    have ep := Bands.Region.P_injective S.hR
    rcases t with ⟨on,h⟩|⟨on,h⟩|⟨on,h⟩
    · rw [ep] at on
      exact .inl ⟨⟨P,rfl,flags.1.mp on⟩,first.mp h⟩
    · rw [ep] at on
      exact .inr (.inl ⟨⟨P,rfl,flags.1.mp on.1⟩,P,rfl,flags.2.1.mp on,second.mp h⟩)
    exact .inr (.inr ⟨S,(pole_flags hc hx C M ht en m P K hr he S).mp ⟨on,sel⟩,h⟩)
  obtain ⟨S,sel⟩ := WallAudit.selected_exists C 𝕃 P
  have ep := Bands.Region.P_injective S.hR
  rintro (⟨⟨R,e,on⟩,h⟩|⟨_,R,e,on,h⟩|⟨S',on,h⟩)
  · have eq := Bands.Region.P_injective e
    subst R
    refine ⟨audit_cap P hr on.1,S,sel,.inl ⟨?_,first.mpr h⟩⟩
    rw [ep]
    exact flags.1.mpr on
  · have eq := Bands.Region.P_injective e
    subst R
    refine ⟨audit_cap P hr on.2.2.2.1.le,S,sel,.inr (.inl ⟨?_,second.mpr h⟩)⟩
    rw [ep]
    exact flags.2.1.mpr on
  have g := (pole_flags hc hx C M ht en m P K hr he S').mpr on
  have bound := on.1.1
  rw [S'.hR] at bound
  exact ⟨audit_cap P hr bound,S',g.2,.inr (.inr ⟨g.1,h⟩)⟩

theorem audit_equiv (D : Piece (n+1)) (hr : 𝕣 ∉ D) (he : 0 < cutSum x D - 2) :
    Audit K D ↔ Rule K D := by
  by_cases region : ∃ P : (𝔇).Region, P.P = D
  · obtain ⟨P,rfl⟩ := region
    exact audit_region hc hx C M ht en m P K hr he
  constructor
  · rintro ⟨_,S,_⟩
    exact (region ⟨_,S.hR⟩).elim
  rintro (⟨⟨R,e,_⟩,_⟩|⟨⟨R,e,_⟩,_⟩|⟨S,_⟩)
  · exact (region ⟨R,e⟩).elim
  · exact (region ⟨R,e⟩).elim
  exact (region ⟨_,S.hR⟩).elim

/-- The same family is retained at every nonnegative threshold. -/
theorem audit_retention (z : ℝ) (hz : 0 ≤ z) :
    procKeep x 𝕣 Audit z = procKeep x 𝕣 Rule z := by
  apply retProc_congr (fun _ => Iff.rfl)
  intro K D
  refine and_congr_right fun hr => and_congr_right fun h => ?_
  rw [cutSum_splitPoint_lift _ _ hr,Retention.threshold] at h
  exact audit_equiv hc hx C M ht en m K D hr (by linarith only [h,hz])

end Reservations.Laminar.WallAudit.Scheduled
#print axioms Reservations.Laminar.WallAudit.Scheduled.audit_retention
