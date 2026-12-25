import Reservations.WallMiddleCharge
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Use the option to ignore a negative exterior award at the same
region. A discarded cell in the middle interval now needs a real
cut witness. There is no exceptional capped-return branch. -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed
open Laminar.HeadSite.Access Laminar.HeadSite
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
  (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : (ProjectionBound.band c x s hs).Region) →
    Fin P.children.card → Fin P.children.card → Prop) (z : ℝ)
local notation "Rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C (everyEdge 𝔇 hx) hc ht 𝕣 enable
  (pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht) pick
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P

open HeadPole Laminar.HeadT1 LowWalls
open Exterior.Proposals Exterior.Exchange Exterior.Trees

local notation "𝔼" => everyEdge 𝔇 hx
local notation "𝕗" => portionAt (T:=K₀) C 𝔼 hc ht
local notation "𝕀" => enlarged C 𝕃 en m
local notation "Base" => pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht
local notation "Policy" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
  (LowWalls.enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) Base (LowWalls.pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a))
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P
local notation "G" => edgeGraph (C.tree P)
local notation "Keep" => procKeep x 𝕣 Policy z
local notation "W" => procWalls x 𝕣 Policy z
local notation "Live" => flexTotal 𝕟 C 𝕗 𝕣 (aboveKeep Keep P.P) P.P P
local notation "Flow" => HeadTripod.Witness.amount (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (aboveKeep Keep P.P) P
local notation "τ" => transit hc hx C ht en P Keep univ
local notation "credit" => fundedAt hc hx C ht en m a P
local notation "debt" => regionBalance hc hx C ht en m a P

local notation "Billed" => jointOpenBill hc hx C ht en m a P
local notation "cell" => site_lossCell 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "β" => incomingOuter (𝔇) P.P
local notation "chosen" => LowWalls.enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)
local notation "picked" => LowWalls.pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)

local notation "proposal" => bestSplit (𝕃)
local notation "residual" => gross_openBill hc hx C ht en m a P
local notation "listing" => gross_selectedList hc hx C ht en (𝕀) (mixedRate C 𝕃 en m a)
local notation "tariff" => Bands.Schedules.splitBill (𝕃) (proposal) P - Bands.Schedules.splitDemand (𝕃) (proposal) P

theorem middle_waiver (hp : pendingRegion hc hx C ht en m a P) (pos : 0 < debt)
    (lo : (Column.y:ℝ) < E) (hi : E < 0.4) (big : 1 < β) :
    headCoeff * 0.7115 + (tariff) < gross_parentGap 𝕟 C 𝕃 hc ht (T:=K₀) P := by
  have hr := hp.1.1.1
  have hm := (hp.1.1.2.resolve_left (fun h => lo.not_ge h.1)).1
  have good : eligibleRegion P := ⟨hr,hi.trans (by norm_num)⟩
  have posExt : (extCost:ℝ) ≠ 0 := by exact_mod_cast (by decide +kernel : extCost ≠ (0:ℚ))
  have award : -((extCost:ℝ)*(𝕃).mixedAward (proposal) P) = P.price * (tariff) := by
    rw [Bands.Schedules.mixedAward,ite_eq_left good]
    field_simp
    <;> ring
  have quote := (le_max_left _ _).trans_lt hp.2.2
  rw [award] at quote
  have transfer := merge_return hc (𝔇) (childReturn_nn 𝕃) (childReturn_root 𝕃) P
  rw [childReturn_high (𝕃) hm lo (hi.le.trans (by norm_num)),ite_eq_right big.not_ge] at transfer
  have paid : P.price * (headCoeff * 0.7115 + (tariff)) < P.price * (residual) := by
    rw [mul_add]
    linarith only [transfer,quote]
  have price : headCoeff * 0.7115 + (tariff) < residual :=
    lt_of_mul_lt_mul_left paid ((𝔇).positive P.level).le
  have owing := sub_pos.mp (pos.trans_le (regionBalance_le hc hx C ht en m a P))
  have due : 0 < Billed := pos_of_mul_pos_right
    ((fundedAt_nonneg hc hx C ht en m a P).trans_lt owing) ((𝔇).positive P.level).le
  rw [gross_openBill,ite_eq_right (open_data hc hx C ht en m a P due).1] at price
  have b := price.trans_le (gross_residual_le hc hx C ht en (𝕀) (mixedRate C 𝕃 en m a) (listing) P)
  rw [gross_perRegion,activeDebt,ite_eq_right (fun h => hm h.1),add_zero,
    gross_freeDebt,ite_eq_right (not_or_intro hr hm)] at b
  exact b

def liveMiddleTest : Prop :=
  ∃ v w, v ≠ w ∧ (D).large = {v,w} ∧
    β ≤ 1 ∧ E + ((D).topDef v + (D).topDef w) + β/2 < 0.577 ∧
      (D).targetCost ≤ 0.06179 ∧
      ∃ q I, (G).Adj v q ∧ ((G).deleteEdges {s(v,q)}).Reachable q w ∧
        2*(HeadTripod.Cell.allowance E + ((D).topDef v + (D).topDef w) - 0.06179) + β < Live v q ∧
        E < Live v q ∧ HeadTripod.Witness.admissible (d:=𝔇) 𝕟 𝕣 (fun _ => False) P.P I ∧
        HeadTripod.Witness.shortfall (x:=x) P.P (Flow v q) I ∧
        HeadTripod.Witness.deficient (x:=x) P.P (Flow v q) I

/-- This also applies to retained cells, so the whole incoming transit
is covered by the child return at every positive middle cell. -/
theorem middle_uncapped (hp : pendingRegion hc hx C ht en m a P) (pos : 0 < debt)
    (lo : (Column.y:ℝ) < E) (hi : E < 0.4) : β ≤ 1 := by
  by_contra! big
  have hr := hp.1.1.1
  have hm := (hp.1.1.2.resolve_left (fun h => lo.not_ge h.1)).1
  have owes := middle_due hc hx C ht en m a P hr hm pos
  have k := (middle_pair_or_wall 𝕟 C 𝕃 hc ht P hr hm lo hi owes).resolve_right
    (fun h => big.not_ge h.2.1)
  obtain ⟨v,w,vw,h⟩ := card_eq_two.mp k
  have pressure := middle_pressure_after_return 𝕟 C 𝕃 hc ht P hr hm lo hi owes
  rw [ite_eq_right big.not_ge] at pressure
  have cap := (cell).middle_capped vw (by rw [h]; ext; simp) lo hi pressure
  have hv := (cell).large_sub (show v ∈ (cell).large by simp [h])
  have hw := (cell).large_sub (show w ∈ (cell).large by simp [h])
  have positive := (mul_nonneg (by norm_num [mu,rho] : (0:ℝ) ≤ (mu:ℝ))
    (childReturn_nn 𝕃 P.P)).trans_lt owes
  exact (middle_waiver hc hx C ht en m a P hp pos lo hi big).not_ge
    (tiny_fee_paid 𝕟 C 𝕃 hc ht (T:=K₀) P hr lo cap.1 vw hv hw cap.2.1 cap.2.2.1 positive)

theorem live_middle_test (hp : pendingRegion hc hx C ht en m a P) (pos : 0 < debt)
    (lo : (Column.y:ℝ) < E) (hi : E < 0.4) (hd : ¬Keep P.P) :
    liveMiddleTest hc hx C ht en m a z P := by
  obtain ⟨v,w,vw,h,large|paid⟩ := middle_test hc hx C ht en m a z P hp pos lo hi hd
  · exact (large.1.not_ge (middle_uncapped hc hx C ht en m a P hp pos lo hi)).elim
  exact ⟨v,w,vw,h,paid⟩

def liveRegion : Prop :=
  screenedRegion hc hx C ht en m a P ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, (Column.y:ℝ) < E → E < 0.4 →
      ¬ procKeep x 𝕣 Policy t P.P → liveMiddleTest hc hx C ht en m a t P

theorem positive_liveRegion (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (pos : 0 < debt) :
    liveRegion hc hx C ht en m a P := by
  have h := positive_screened hc hx C ht en m a P ok ha pos
  exact ⟨h,fun t _ => live_middle_test hc hx C ht en m a t P h.1 pos⟩

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.positive_liveRegion
