import Reservations.CloudRestoreRebate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The actual cost of the purchased table at the common target.
The second half of the budget is available for the exterior sample. -/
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
local notation "debit" => (gamma:ℝ) * (∫ z in (0:ℝ)..1, balance z) - atSites (𝕃) (H.mateFee C far en)
local notation "head" => fun tab => headAt hc 𝕃 tab (Bands.Schedules.mixedScore 𝕃 (HeadT1.bestSplit 𝕃)) uniform

theorem selected_rebate (tab : Retention.Table) {ε : ℝ}
    (hp : (gamma:ℝ)*ε ≤ (extCost:ℝ)*((precision:ℝ)/2))
    (price : tab.average ≤ ChainWalls.limitedMean 𝕟 C 𝕃 hc ht ht enable pick hn2
      (discounts C (𝕃) (𝕣)) + ε) :
    (head) tab ≤ charge - (debit) + (extCost:ℝ)*((precision:ℝ)/2) := by
  dsimp only
  rw [direction_open]
  have paid := discount_average 𝕟 C (𝕃) hc ht ht (𝕣) (extraEnabled (𝕃) en)
    (H.stopAt far) (rule) (fees) hn2 (ChainWalls.bill_nn (T:=K₀) 𝕟 C (𝕃) hc ht enable pick)
    (terminal_integrable 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (extraEnabled (𝕃) en)
      (fun _ => False) (rule) (fees))
    (terminal_run 𝕟 C (𝕃) hc ht ht (𝕣) (extraEnabled (𝕃) en)
      (fun _ => False) (rule) (fees))
  have settled := H.paid_site_sum C far en hc
  unfold ChainWalls.limitedMean at price
  have h := mul_le_mul_of_nonneg_left (price.trans (add_le_add paid le_rfl)) HeadPole.gamma_nn
  unfold Initial.Access.extraCharge Initial.Access.retainedCharge siteHeadCharge headAt
  linarith only [h,hp,settled]

include hn2 in
theorem rebate_table (rev : ReverseCover (𝕃) C)
    (e1 : ∀ K' (P : (𝔇).Region), enable K' P.P → Grid.excess x P.P ≤ 2)
    (e3 : ∀ K' (P : (𝔇).Region) i j, pick K' P i j → Grid.excess x P.P ≤ 2) :
    ∃ tab : Retention.Table, BuyOpen hc 𝕃 ht C tab ∧
      (head) tab ≤ charge - (debit) + (extCost:ℝ)*((precision:ℝ)/2) := by
  obtain ⟨ε,he,hp⟩ := table_budget
  have half : (gamma:ℝ)*(ε/2) ≤ (extCost:ℝ)*((precision:ℝ)/2) := by
    rw [← mul_div_assoc,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hp (by norm_num)
  obtain ⟨tab,buy,price⟩ := ChainWalls.buyOpen_limited 𝕟 C (𝕃) hc ht enable pick hn2
    (discounts C (𝕃) (𝕣)) (fun z _ => ChainWalls.discounts_valid 𝕟 C hc ht hn2 ht (𝕣)
      (𝕃) rev (rule) z) e1 e3 (half_pos he)
  exact ⟨tab,buy,selected_rebate hc hx C ht hn2 enable pick H far en tab half price⟩

end Reservations.Manuscript
#print axioms Reservations.Manuscript.selected_rebate
#print axioms Reservations.Manuscript.rebate_table
