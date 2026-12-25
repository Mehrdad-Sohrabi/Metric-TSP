import Reservations.CloudAchievedFit
import Reservations.CloudAchievedResult
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Bound the printed tour from the actual price at each rational
threshold. The real-valued comparison table is used only in the proof. -/
noncomputable section
namespace Reservations.Manuscript
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Laminar.HeadSite Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 5600000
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
variable (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) →
      (P : (ProjectionBound.band c x s hs).Region) → Fin P.children.card → Fin P.children.card → Prop)
local notation "rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C (𝔼) hc ht (𝕣) enable
  (pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht) pick
local notation "fees" => ChainWalls.bill (T:=K₀) 𝕟 C (𝕃) hc ht enable pick

variable {Z : SiteRequests (provided (ProjectionBound.band c x s hs) hx)}
  (H : Z.Selection) (far : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → ℝ)
  (en : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → Prop)


local notation "balance" => terminalGain 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (extraEnabled (𝕃) en)
  (H.stopAt (openDirection H)) (rule) (fees)

local notation "charge" => Initial.Access.extraCharge hc hx C ht H far en uniform
local notation "rebate" => (gamma:ℝ) * (∫ z in (0:ℝ)..1, balance z) - atSites (𝕃) (H.mateFee C far en)
local notation "head" => fun tab => headAt hc 𝕃 tab (Bands.Schedules.mixedScore 𝕃 (HeadT1.bestSplit 𝕃)) uniform


local notation "needed" => ChainWalls.limitedAmount 𝕟 C 𝕃 hc ht hn2 ht (𝕣) (rule) (fees) (discounts C (𝕃) (𝕣))


theorem point_price {scale F gap fix z : ℝ} {f g : ℝ → ℝ}
    (h : f z ≤ g z) (pos : 0 < scale) :
    (Retention.term (Retention.net F gap fix f) z + (debit:ℝ))*scale ≤
      (Retention.term (Retention.net F gap fix g) z + (debit:ℝ))*scale := by
  unfold Retention.term Retention.net
  have ht : 0 ≤ (t:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ t)
  exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h HeadPole.gamma_nn)) le_rfl) ht)) le_rfl) pos.le

include hn2 in
theorem strict_from_purchases {scale y : ℝ} (pos : 0 < scale)
    {T : Finset (Label (n+1))} (W : Realized 𝕃 T)
    (hn : 3 ≤ n+1) (unit : lpCost c x = 1) (rx : RationalData x)
    (E : H.plan.Placed C) (mid : Finset (Fin (C.fullPrescription K₀).count))
    {X : Finset C.Edge} {surplus : ℝ}
    (disjoint : Disjoint X E.credited) (edges : ∀ a ∈ E.credited, CreditEdge C 𝕃 a)
    (valid : ∀ a ∈ X, CreditEdge C 𝕃 a) (extra : surplus ≤ chargedAmount C 𝕃 X)
    (cap : let links := ((C.fullPrescription K₀).withMid mid).links 𝕃 hc ht
      links.path - pathAt hc links W (𝕃).sideCredit uniform ≤
        -((R:ℝ)*(𝕃).art) - atSites 𝕃 (Paths.Global.improvement 𝕃))
    (sep : MiddleSeparates C 𝕃 (K:=K₀) mid)
    (bill : let m := metricData hn hc hx unit ht
       physicalTotal hc hx C ht W rx H E far en uniform -
         surplus - (extCost:ℝ)*((precision:ℝ)/2) - (rebate) -
         (Reservations.Directed.childRoom hc 𝕃 + exteriorCredit 𝕃 uniform) +
         Discount.Cutoff.earnings rx W ≤
           sharedAllowance W hc (m.H (𝔇).u) (m.D (𝔇).u) uniform +
           shiftRoom (m.H (𝔇).u) (m.D (𝔇).u) (m.residual (𝔇).u))
    (covers : let links := ((C.fullPrescription K₀).withMid mid).links 𝕃 hc ht
      ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 →
        y ≤ (Retention.term (Retention.net links.ledger.F
          (mergeGap c x K₀ (𝔇).u) links.ledger.fix (needed)) z + (debit:ℝ)) * scale) :
    y < uniform * scale := by
  obtain ⟨tab,fit,estimate⟩ := rebate_fit hc hx C ht hn2 enable pick H far en
  refine printed_cost (δ:=(precision:ℝ)/2) hc ht W C pos hn unit rx H E tab mid
    disjoint edges valid extra cap (le_of_eq (add_halves _)) sep estimate bill ?_
  intro links z hz _
  exact (covers z hz).trans (point_price (fit z ⟨hz.1,hz.2.le⟩) pos)

end Reservations.Manuscript
#print axioms Reservations.Manuscript.strict_from_purchases
