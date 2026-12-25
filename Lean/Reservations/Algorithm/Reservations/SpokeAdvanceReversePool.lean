import Reservations.SiteReverseDue
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Recovering the incoming half of a wide nominally plain partner

On (y+0.025,y+0.0735] the ordinary price target is the plain one.
The actual assignment nevertheless supplies both orientations. This
lemma retains the additional incoming half in the site ledger.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

def reverseWindow (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m) :=
  lowMixed L rx i = false ∧ largeEx L i ≤ (Sites.yPlus:ℝ)

theorem wide_settlement (H : (𝒵).Selection) (E : H.plan.Placed C)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (h : soleReverse L i) (hw : reverseWindow L rx i) :
    discountedSiteCost L rx p q t l i + (gamma:ℝ)/2 * q i (largerEnd L i) ≤
      (𝒵).ordinary i + H.fixed E i + residualLow L rx i (q i) := by
  have hz := h.1
  have hf := low_fixed_paid H E full hq hz
  have hvol : q i (L.U i) + q i (L.V i) ≤ (𝒵).total i := by
    rw [total_eq,low_pool_eq _ _ _ _ _ hz,low_pool_eq _ _ _ _ _ hz]
    exact le_add_of_le_of_nonneg (add_le_add (le_max_right ..) (le_max_right ..)) (le_max_left ..)
  have hh : ¬ highSingle L i := fun h => hz.not_ge (Incidence.paperPolicy.ordered'.trans h.1)
  let need := fun U => (L.localPlan (L.site i)).grossLow (L.step i) U
    (lowMixed L rx i) (q i U) + lowShortfall L i U (q i U)
  have he := (largerEnd_spec L i).2
  have hg : need (largerEnd L i) = (gamma:ℝ)*q i (largerEnd L i) := by
    have ha : (L.localPlan (L.site i)).hasLow (L.step i) (largerEnd L i) = true := h.2.2.2
    simp only [need,grossLow,lowShortfall,he,ha,h.2.1.not_ge,hw.1,Bool.false_eq_true,
      ite_false,ite_true,and_false,add_zero]
  have hin := low_incoming p q t l w hz (U:=largerEnd L i) (he.trans_le hw.2)
  have hs := low_gross_paid p t l w hq hz (smallerEnd_spec L i).1
  change need (smallerEnd L i) ≤ _ at hs
  have har : need (L.U i) + need (L.V i) + (gamma:ℝ)/2*q i (largerEnd L i) ≤
      (𝒵).ordinary i := by
    rw [ends_permute L i need,hg,SiteRequests.ordinary,inTotal,ends_permute L i ((𝒵).incoming i)]
    rw [ends_permute L i (q i)] at hvol
    linarith only [hs,mul_le_mul_of_nonneg_left hin gamma_nn,mul_le_mul_of_nonneg_left hvol gamma_nn]
  dsimp only [need] at har
  rw [discountedSiteCost,siteReturn,ite_eq_right hh,lowerNetSiteCost,ite_eq_right hh,
    allSiteCost,ite_eq_left hz]
  unfold residualLow lowPending lowRow lowContactCost lowBase
  dsimp only
  rw [show (L.step i).U = L.U i from rfl,show (L.step i).V = L.V i from rfl]
  linarith only [har,hf]

/-- Retain the fixed-label credit in the large member comparison. -/
theorem wide_base (rx : RationalData x) (h : soleReverse L i)
    (hw : reverseWindow L rx i) (b : ℝ) :
    (Sites.Pb (exactRate L rx i) (exactLarge L rx i):ℝ) +
      ((if Sites.Low.isMixed false (exactLarge L rx i) then Sites.γ/5 else 0:ℚ):ℝ) +
      (Sites.chosen (exactRate L rx i):ℝ) ≤ lowBase L rx i (largerEnd L i) b := by
  have hv := (largerEnd_spec L i).2
  have he := not_le.mpr (hv.symm ▸ h.2.1 : (y:ℝ) < cutSum x (largerEnd L i)-2)
  have hh : (L.localPlan (L.site i)).hasLow (L.step i) (largerEnd L i) = true := h.2.2.2
  have hm := hw.1
  rw [lowMixed,h.2.2.1] at hm
  rw [lowBase,baseLow,lowFixed,lowShortfall,hw.1]
  simp only [hh,hm,ite_true,he,ite_false,true_and,add_zero,Bool.false_eq_true,Rat.cast_zero]
  rw [Sites.Pb,Rat.cast_sub,contactCharge_cast,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
    exactRate_cast,exactLarge_cast,hv]
  rw [Rat.cast_div,show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.γ = gamma from rfl]
  exact le_rfl

end Reservations.Assembly
