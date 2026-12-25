import Reservations.WallChainActivate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The activated head estimate pays for the discounted continuations
without changing either the rate map or the site allowance. -/

noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open HeadSite HeadSite.Access HeadT1
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (r : HeadTripod.Rows C)
local notation "rt" => Fin.last n
local notation "edges" => everyEdge d hx
local notation "M" => shares C (edges) hc ht (T:=T) (rt)
local notation "W" => siteWeights C L hc ht (T:=T) (rt)
local notation "castPd" => Fin.castAdd (Finset.card (zeroEdges c T))
local notation "node" => cellOf hn C (W) (Prod.fst r) (Prod.snd r)
local notation "capAt" => cutoffOf hn C (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "lostAt" => stepLoss hn C (edges) hc ht (T:=T) (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "sp" => arrival hc d.u
local notation "localP" => birth hc d.u
local notation "initN" => sideNode hn (adjOf C (Prod.fst r)) (Prod.snd r)
local notation "size" => Finset.card (destination C r)
local notation "sched" => ofBands d hn

local notation "lostStep" => lost hn C (edges) hc ht (T:=T) (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "used" => spent hn C L hc ht (T:=T) (rt) r
local notation "gap" => skipped hc d.u
local notation "share" => fun i => M (Prod.fst r) (Prod.snd r) (Subtype.val (node i))

local notation "carry" => onward (T:=T) hn C L hc ht r
local notation "Y" => localMass hn C (edges) hc ht (T:=T) (W) (rt)
local notation "oldLoss" => reachedLoss hn C (edges) hc ht (T:=T) (W) (rt)
local notation "extraPrice" => schedCost (T:=T) hn C L hc ht
local notation "nrows" => Fin (Fintype.card C.Edge)

local notation "Q" => augmented (T:=T) hn C L hc ht
local notation "arrive" => augmentedRow (T:=T) hn C L hc ht r
local notation "drop" => drops hn C (edges) hc ht (T:=T) (W) (rt) (Prod.fst r) (Prod.snd r)
local notation "Hd" => linkOut C (edges) hc ht (T:=T)
local notation "F" => Child.distribution
local notation "E" => Grid.excess x
local notation "prefers" => site_prefers C L hc ht (T:=T) (rt)

variable (en : Piece (n+1) → Prop)
local notation "holdRow" => fun q => preserve C L q en
local notation "entered" => enters hn C (edges) hc ht (T:=T) (W) (rt)
local notation "arrivals" => augmentedRow (T:=T) hn C L hc ht
local notation "adjExtra" => paidExtra (T:=T) hn C L hc ht en

local notation "Qr" => routedRow (T:=T) hn C L hc ht r en
local notation "Qa" => adjusted (T:=T) hn C L hc ht en
local notation "rtReturn" => HeadSite.Access.routedReturn (T:=T) hn C L hc ht (rt) en
open HeadPole

variable (m a : Piece (n+1) → ℝ) (ok : HeadSite.Access.FinalCredit C L m en)
  (ha : ∀ U ∈ L.removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok

local notation "activePay" => HeadSite.Access.activeReturn (T:=T) hn C L hc ht en m a

include ha

theorem marked_payment :
    (gamma:ℝ)*(oldLoss + adjExtra) + L.sumFinal (noFlow (rt)) ≤
      headCoeff * (L.exterior + ∑ P : d.Region, P.price *
        site_secondCost hn C L hc ht (T:=T) (W) (rt) P) +
      (∑ U ∈ members c, (gamma:ℝ)*rho*(gap U * capQ L (rt) U)) +
      (∑ U ∈ members c ∩ L.removals, activePay U) +
      contCoeff * L.sumFinal (fun P U => P.outer U * F (min (E P.P) (E U))) := by
  have h₁ := adjusted_saved_flow hn C L hc ht (T:=T) en
  have h₂ := marked_skipped hn C L hc ht (T:=T) en m a ok ha
  have h₃ := mul_le_mul_of_nonneg_left (drop_paid hn C L hc ht (T:=T) (rt)) head_nn
  rw [adjusted_cost]
  unfold three Bands.Schedules.sumFinal
  simp only [sum_add_distrib,mul_assoc (Column.mu:ℝ),mul_assoc (rho:ℝ),← mul_sum,HeadT1.sum_local]
  unfold headCoeff at h₃
  unfold contCoeff shift Bands.Schedules.sumFinal at h₁
  simp only [← mul_sum] at h₂
  linarith only [h₁,h₂,h₃]


end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.marked_payment

namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite.Access
open Laminar.HeadSite (everyEdge siteWeights site_secondCost siteDelta activeGift neutral)
set_option maxHeartbeats 4700000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕄" => HeadT1.bestSplit 𝕃
local notation "𝔼" => everyEdge (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "W" => siteWeights C 𝕃 hc ht (T := K₀) 𝕣
local notation "𝔻" => site_secondCost 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣
variable (en stop : Piece (n+1) → Prop)
local notation "𝕏" => Reservations.Laminar.HeadSite.Access.retainedNeed 𝕟 C 𝕃 hc ht (T := K₀) 𝕣 en stop

variable (m a : Piece (n+1) → ℝ)
theorem activation_price_with_walls (ok : FinalCredit C 𝕃 m en) (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1) (β : ℝ) :
    retainedCharge hc hx C ht en stop β - atSites 𝕃 (memberBill 𝕃) + activeGift hc 𝕃 +
      (gamma:ℝ)*ChainWalls.paidExtra (T:=K₀) 𝕟 C 𝕃 hc ht en ≤
      activatedBalance hc hx C ht en stop m a β + (R:ℝ)*(𝕃).art := by
  have h₀ := saved_account (s := s) (hs := hs) hc hx 𝕏 β
  have h := ChainWalls.marked_payment 𝕟 C 𝕃 hc ht (T := K₀) en m a ok ha
  change _ ≤ HeadPole.headCoeff * ((𝕃).exterior + ∑ P : (𝔇).Region, P.price * 𝔻 P) +
      (∑ U ∈ members c, skipDue (s := s) (hs := hs) hc hx U) +
      (∑ U ∈ members c ∩ (𝕃).removals, activeReturn 𝕟 C 𝕃 hc ht (T:=K₀) en m a U) +
      HeadPole.contCoeff * (𝕃).sumFinal shiftPay at h
  unfold retainedCharge activatedBalance
  unfold Reservations.Laminar.HeadSite.Access.retainedNeed at h₀ ⊢
  rw [site_delta_sum]
  simp only [activatedChange,activeReturn,sum_add_distrib,← mul_sum] at h h₀ ⊢
  linarith only [h,h₀]


end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.activation_price_with_walls
