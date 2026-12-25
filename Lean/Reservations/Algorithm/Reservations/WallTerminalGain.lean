import Reservations.WallTerminalRows
import Reservations.WallSiteFees
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
Use the actual gain as a signed, piecewise constant quantity.
Only terminal shares and the fee of a retained wall depend on
the threshold. The old access credits have already been averaged.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands HeadT1 ChainWalls
set_option maxHeartbeats 1700000
set_option maxRecDepth 9700
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {T K₀ : Finset (Label n)} (hn : 0 < n) (C : ChildTrees d)
  (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
  (root : Fin n) (en stop : Piece n → Prop) (rule : RetRule n)
  (fee : (Piece n → Prop) → Finset (Piece n) → ℝ)
local notation "E" => everyEdge d hx
local notation "W" => siteWeights C L hc ht (T:=T) root
local notation "M" => shares C (E) hc ht (T:=T) root
local notation "prior" => prefixCost hn C (E) hc ht (T:=T) (W) root
local notation "lossAt" => chainLoss hn C (E) hc ht (T:=T)
local notation "att" => attachmentTotal C L hc ht (T:=T)
local notation "restored" => recover hn C L hc ht (T:=T) root en stop
local notation "castPd" => Fin.castAdd (Finset.card (zeroEdges c T))
local notation "entryCost" => prefixBound hn C (E) hc ht (T:=T) (W) root

local notation "netRow" => terminalGain hn C L hc ht (T:=T) root en stop rule fee

theorem terminal_integrable :
    IntervalIntegrable (netRow) MeasureTheory.volume 0 1 := by
  have step (f : ℝ → ℝ) (nn : ∀ t, 0 ≤ f t) :
      IntervalIntegrable (fun z => f (netRow z)) MeasureTheory.volume 0 1 := by
    have falls : Retention.FallsBetween (keepBreaks x root) (fun z => f (netRow z)) := by
      intro z w _ zw _ free
      change f (netRow w) ≤ f (netRow z)
      rw [terminal_eq,terminal_eq,procKeep_const x root rule zw free,
        procWalls_const x root rule zw free]
    exact falls.integrable fun _ _ => nn _
  have eq : (netRow) = fun z => max 0 (netRow z) - max 0 (-(netRow z)) := by
    funext z
    rcases le_total 0 (netRow z) with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]
  rw [eq]
  exact (step (fun t => max 0 t) (fun _ => le_max_left _ _)).sub
    (step (fun t => max 0 (-t)) (fun _ => le_max_left _ _))

theorem terminal_run (z : ℝ) :
    running hn C L hc ht hT root rule fee z =
      prior + (∑ r, restored r) - att - netRow z := by
  unfold running
  rw [pool_loss hn C L hc ht hT root rule z,terminal_eq]
  ring

theorem terminal_estimate (hn2 : 2 ≤ n) (nn : ∀ K S, 0 ≤ fee K S) :
    (∫ z in (0:ℝ)..1, ChainWalls.amount hn C L hc ht hn2 hT root rule fee z) ≤
      Reservations.Laminar.HeadSite.Access.retainedNeed hn C L hc ht (T:=T) root en stop + mutedTotal L hc root en stop -
        (∫ z in (0:ℝ)..1, netRow z) := by
  have fixed := intervalIntegrable_const (a := (0:ℝ)) (b := (1:ℝ))
    (μ := MeasureTheory.volume) (c := prior + (∑ r, restored r) - att)
  have hi := terminal_integrable hn C L hc ht (T:=T) root en stop rule fee
  have cap := mean_bound hn C L hc ht hn2 hT root rule fee nn
    (f:=fun z => prior + (∑ r, restored r) - att - netRow z)
    (fixed.sub hi) (fun z _ => (terminal_run hn C L hc ht hT root en stop rule fee z).le)
  rw [intervalIntegral.integral_sub fixed hi,intervalIntegral.integral_const,
    sub_zero,one_smul,prefixCost_eq,attachment_members] at cap
  have rel := retained_root hn C L hc ht (T:=T) root en stop
  unfold rootNeed at rel
  simp only [rootOpening,mul_sub,sum_sub_distrib] at rel
  linarith only [cap,rel,root_clear C L hc ht (T:=T) root]

end Reservations.Laminar.HeadSite.Access
end

noncomputable section
namespace Reservations.Manuscript
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Laminar.HeadSite Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 1800000
set_option maxRecDepth 11500
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (C : ChildTrees (ProjectionBound.band c x s hs)) {K₀ : Finset (Label (n+1))}
    (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge (𝔇) hx
variable {Z : SiteRequests (provided (ProjectionBound.band c x s hs) hx)}
  (H : Z.Selection) (far : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → ℝ)
  (en : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → Prop)
local notation "before" => Reservations.Laminar.HeadSite.Access.retainedNeed 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (extraEnabled (𝕃) en) (H.stopAt far)


open Review.Initial.Access.LowWalls
variable (m : Activation (n+1))
local notation "onCell" => extraEnabled (𝕃) en
local notation "enabled" => enable hc hx C ht (onCell) m
local notation "selected" => pick hc hx C ht (onCell) m
local notation "avg" => ChainWalls.mean 𝕟 C (𝕃) hc ht ht (enabled) (selected) hn2

local notation "rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C (𝔼) hc ht (𝕣) (enabled)
  (pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht) (selected)
local notation "fees" => ChainWalls.bill (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)



local notation "balance" => terminalGain 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (onCell)
  (H.stopAt far) (rule) (fees)

theorem wallSaving_terminal :
    (gamma:ℝ) * (∫ z in (0:ℝ)..1, balance z) - atSites (𝕃) (H.restorePair far en) ≤
      wallSaving hc hx C ht hn2 H far en m := by
  rw [H.restorePair_sum far en hc]
  refine le_trans ?_ (le_max_right _ _)
  have paid := terminal_estimate 𝕟 C (𝕃) hc ht ht (𝕣) (onCell) (H.stopAt far) (rule) (fees) hn2
    (ChainWalls.bill_nn (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected))
  unfold ChainWalls.mean
  linarith only [mul_le_mul_of_nonneg_left paid HeadPole.gamma_nn]

end Reservations.Manuscript
#print axioms Reservations.Laminar.HeadSite.Access.terminal_estimate
#print axioms Reservations.Manuscript.wallSaving_terminal
