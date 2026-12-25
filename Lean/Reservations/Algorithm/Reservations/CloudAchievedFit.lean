import Reservations.CloudAchievedRebate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The proof table may refine the interval partition arbitrarily. The
machine compares its finite set of outputs to the pointwise bill, a
condition on the purchases independent of this table. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix HeadSite HeadSite.Access
open scoped Classical
set_option maxHeartbeats 4600000
set_option maxRecDepth 14000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
    (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : d.Region) →
      Fin P.children.card → Fin P.children.card → Prop)
local notation "root" => Fin.last n
local notation "E" => everyEdge d hx
local notation "por" => portionAt (T:=T) C (E) hc ht
local notation "other" => pairOnCut (T:=T) hn C L hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=T) hn C (E) hc ht (root) enable (other) pick

variable (z : ℝ) (hn2 : 2 ≤ n+1) (discount : Finset (Cities (n+1)) → Option ℝ)
local notation "K" => procKeep x (root) (rule) z
local notation "Ws" => procWalls x (root) (rule) z
local notation "F" => Ret d hn (K) (procKeep_top x (root) (rule) z) (procKeep_single x (root) (rule) z)
local notation "spec" => procChainSpec hn C (E) hc ht hT (root) (rule) z
local notation "pool" => procChainPool hn C (E) hc ht hT (root) (rule) z
local notation "cheap" => procChainPool_cheap hn C (E) hc ht hT (root) (rule) z
local notation "B" => PoolWallWith hn C (E) hc ht (root) (pool)
local notation "diag" => headDiag hn C hc hn2 hT (root) (spec)
local notation "tests" => headTests hn C hc hn2 hT (root) (spec)
local notation "sps" => poolSpsWith hn2 hT (spec) (cheap)

local notation "fees" => bill (T:=T) hn C L hc ht enable pick
local notation "needed" => limitedAmount hn C L hc ht hn2 hT (root) (rule) (fees) discount
local notation "pools" => procChainPool hn C (E) hc ht hT (root) (rule)
local notation "atDiag" => fun w : ℝ => headDiag hn C hc hn2 hT (root)
    (procChainSpec hn C (E) hc ht hT (root) (rule) w)


include hn2 in
theorem fitted_budget {ε : ℝ} (he : 0 < ε) :
    ∃ tab : Retention.Table, (∀ z ∈ Set.Ioc (0:ℝ) 1, needed z ≤ tab.value z) ∧
      tab.average ≤ limitedMean hn C L hc ht hT enable pick hn2 discount + ε := by
  have pos := bill_nn (T:=T) hn C L hc ht enable pick
  have hg := limited_integrable hn C L hc ht hn2 hT (root) (rule) (fees) discount pos
  obtain ⟨b,lb⟩ := limited_lower hn C L hc ht hn2 hT (root) (rule) (fees) discount pos
  obtain ⟨tab,h,price⟩ := Retention.Table.exists_fit_le (needed) (keepBreaks x (root)) b
    lb (limited_falls hn C L hc ht hn2 hT (root) (rule) (fees) discount)
    (needed) hg (fun _ _ => le_rfl) he
  exact ⟨tab,h,price⟩

end Reservations.Laminar.ChainWalls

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
local notation "debit" => (gamma:ℝ) * (∫ z in (0:ℝ)..1, balance z) - atSites (𝕃) (H.mateFee C far en)
local notation "head" => fun tab => headAt hc 𝕃 tab (Bands.Schedules.mixedScore 𝕃 (HeadT1.bestSplit 𝕃)) uniform


local notation "needed" => ChainWalls.limitedAmount 𝕟 C 𝕃 hc ht hn2 ht (𝕣) (rule) (fees) (discounts C (𝕃) (𝕣))

theorem rebate_fit :
    ∃ tab : Retention.Table, (∀ z ∈ Set.Ioc (0:ℝ) 1, needed z ≤ tab.value z) ∧
      (head) tab ≤ charge - (debit) + (extCost:ℝ)*((precision:ℝ)/2) := by
  obtain ⟨ε,he,hp⟩ := table_budget
  have half : (gamma:ℝ)*(ε/2) ≤ (extCost:ℝ)*((precision:ℝ)/2) := by
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hp (by norm_num)
  obtain ⟨tab,buy,price⟩ := ChainWalls.fitted_budget 𝕟 C (𝕃) hc ht ht enable pick hn2
    (discounts C (𝕃) (𝕣)) (half_pos he)
  exact ⟨tab,buy,selected_rebate hc hx C ht hn2 enable pick H far en tab half price⟩

end Reservations.Manuscript
#print axioms Reservations.Manuscript.rebate_fit
