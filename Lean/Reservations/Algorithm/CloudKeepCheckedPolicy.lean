import CloudKeepCheckedRule
import Reservations.WallGate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Identifying the measured wall test with the policy on reported cuts

Both ordinary rules use the same activation. At a measured edge the
unrestricted shortfall test implies the retained-family test. Conversely,
the unrestricted test is part of the edge selector itself.
-/
noncomputable section
namespace Reservations.Paper.Keep.Checked
open TSPGap RecursiveTSP Finset Classical Column Grid Bands Laminar
open HeadTripod HeadSite HeadSite.Access Review.Initial.Access
set_option maxHeartbeats 2000000
set_option maxRecDepth 10500

variable {n : ℕ} {c x : Vec (n+1)} {s : ℚ}
    {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ)}
    (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
    (en : Piece (n+1) → Prop) (m : Piece (n+1) → ℝ)
    (act : LowWalls.Activation (n+1))
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => Schedules.provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge (𝔇) hx
local notation "Original" => enlarged C (𝕃) en m
local notation "testDue" => WallAudit.Checked.due hc hx C (𝕃) ht (loss hc hx C (𝕃) ht en)
local notation "on₀" => WallAudit.Scheduled.enable hc hx C (𝕃) ht en (Original)
local notation "pick₀" => WallAudit.Scheduled.pick hc hx C (𝕃) ht en (Original)
local notation "on₁" => LowWalls.enable hc hx C ht en act
local notation "pick₁" => LowWalls.pick hc hx C ht en act
local notation "other" => pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht
variable (money : act.amount = enlarged C (Schedules.provided (ProjectionBound.band c x s hs) hx) en m)
    (live : act.due = WallAudit.Checked.due hc hx C (Schedules.provided (ProjectionBound.band c x s hs) hx) ht
      (loss hc hx C (Schedules.provided (ProjectionBound.band c x s hs) hx) ht en))
include money live

private theorem allowed_iff (R : (𝔇).Region) :
    LowWalls.allowed hc hx C ht en act R ↔
      testDue R.P ∧ WallAudit.Scheduled.allowed hc hx C (𝕃) ht en Original R := by
  unfold LowWalls.allowed WallAudit.Scheduled.allowed
  rw [money,live]
  exact ⟨fun ⟨h,k,d,f⟩ => ⟨d,h,k,f⟩,fun ⟨d,h,k,f⟩ => ⟨h,k,d,f⟩⟩

private theorem enable_iff (A : Piece (n+1) → Prop) (D : Piece (n+1)) :
    on₁ A D ↔ testDue D ∧ on₀ A D := by
  unfold LowWalls.enable WallAudit.Scheduled.enable
  simp only [allowed_iff hc hx C ht en m act money live]
  constructor
  · rintro ⟨R,rfl,d,ok⟩
    exact ⟨d,R,rfl,ok⟩
  rintro ⟨d,R,rfl,ok⟩
  exact ⟨R,rfl,d,ok⟩

private theorem picked_iff (A : Piece (n+1) → Prop) {D : Piece (n+1)} (S : WallSplit C D) :
    (pick₁ A S.R S.a S.a' ∧ Witness.stop (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 A S.R S.a S.a') ↔
      testDue D ∧ pick₀ A S.R S.a S.a' ∧
        WallAudit.Checked.fullStop (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 A S.R S.a S.a' := by
  unfold LowWalls.pick WallAudit.Scheduled.pick
  rw [allowed_iff hc hx C ht en m act money live]
  constructor
  · rintro ⟨⟨⟨d,on⟩,free,p⟩,stop⟩
    exact ⟨S.hR ▸ d,⟨on,p⟩,stop.1,free⟩
  rintro ⟨d,⟨on,p⟩,stop⟩
  exact ⟨⟨⟨S.hR.symm ▸ d,on⟩,stop.2,p⟩,
    WallAudit.Checked.fullStop_pass (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 A S.R S.a S.a' stop⟩

theorem rule_activation :
    rule hc hx C (𝕃) ht en m =
      Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (on₁) (other) (pick₁) := by
  funext A D
  apply propext
  simp only [rule, WallAudit.Checked.rule, Witness.rule,
    enable_iff hc hx C ht en m act money live, picked_iff hc hx C ht en m act money live,
    exists_and_left]
  constructor
  · rintro ⟨d,(⟨e,f⟩|⟨e,f⟩|s)⟩
    · exact .inl ⟨⟨d,e⟩,f⟩
    · exact .inr (.inl ⟨⟨d,e⟩,f⟩)
    exact .inr (.inr ⟨d,s⟩)
  rintro (⟨⟨d,e⟩,f⟩|⟨⟨d,e⟩,f⟩|⟨d,s⟩)
  · exact ⟨d,.inl ⟨e,f⟩⟩
  · exact ⟨d,.inr (.inl ⟨e,f⟩)⟩
  exact ⟨d,.inr (.inr s)⟩

end Reservations.Paper.Keep.Checked
#print axioms Reservations.Paper.Keep.Checked.rule_activation
