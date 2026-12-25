import Reservations.SiteDenseContact
import Reservations.JointBudget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Pointwise high charges paid by the actual selected spoke family (§§11,12)

The selection uses the spoke line. In particular, even at z = 0.61
the signed payment is used on a selected site, including the negative
omission for several components.
-/
namespace Reservations.Sites
set_option maxHeartbeats 1300000

theorem past_tent {z : ℚ} (hz : 0.70 ≤ z) (E : ℚ) :
    improvement false z E ≤ 0 := by
  have h₁ := le_max_left (0:ℚ) (zc-z)
  have h₂ := le_max_right (0:ℚ) (z-zc)
  have h₃ := mul_nonneg (by decide +kernel : 0 ≤ lam) (le_max_left (0:ℚ) (E₀ z-E))
  have h₄ : zc ≤ 0.635 := by decide +kernel
  simp only [improvement,Bool.false_eq_true,ite_false,tent,posPart]
  linarith only [hz,h₁,h₂,h₃,h₄]

end Reservations.Sites

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Discount
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)
  {a : Fin L.m → ℝ} {C : ChildTrees D} {p : Fin L.m → ℝ}
  {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}

def activeAmount (i : Fin L.m) :=
  if i ∈ activeSpokes L rx then highImprovement L rx i - highUnused L rx i + spokeCharge L rx i
  else 0

theorem activeAmount_eq (i : Fin L.m) : L.price i * activeAmount L rx i = payment L rx i := by
  rw [activeAmount,Discount.payment,Discount.item]
  split <;> ring

theorem inactive_upper {i : Fin L.m} (hi : highSingle L i)
    (hl : highLower L rx i = false) (hn : i ∉ activeSpokes L rx) :
    highImprovement L rx i ≤ 0 := by
  rcases le_total (L.trial i).z 0.61 with hh|hh
  · exact (through_upper L rx i hi hh).2 (.inr hl)
  rcases le_total (L.trial i).z 0.70 with hz|hz
  · have hp : spokeSaving L rx i ≤ 0 :=
      le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_univ _,hi,hh,hz,h⟩)
    rw [spokeSaving_eq] at hp
    exact (line_estimate L rx i hh).trans hp
  have hu : 0.70 ≤ exactRate L rx i := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactRate_cast,show ((0.70:ℚ):ℝ) = 0.70 by norm_num]
    exact hz
  rw [highImprovement,hl]
  exact (Grid.sc_le (Sites.past_tent hu _)).trans_eq Rat.cast_zero

theorem dense_correction {i : Fin L.m} (hw : WitnessDirections L w)
    (full : ∀ R, (L.localPlan R).Full) (hi : highSingle L i)
    (hpos : 0 < (L.trial i).x) (u : ℝ)
    (hm : ¬ (i ∈ activeSpokes L rx ∧ 2 ≤ (L.step i).increase (L.site i))) :
    countCorrection L rx i u (w i) ≤ activeAmount L rx i := by
  have he : 0 ≤ highExteriorExtra L i := by
    rw [highExteriorExtra]
    exact mul_nonneg (by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ*chi)) (le_max_left ..)
  rw [activeAmount]
  by_cases hs : i ∈ activeSpokes L rx
  · have hz := (mem_filter.mp hs).2.2.1
    have h2 : ¬2 ≤ (L.step i).increase (L.site i) := fun h => hm ⟨hs,h⟩
    rw [ite_eq_left hs,strict_upper_correction L rx hw (full _) hi (lower_false L rx i hz) hpos,
      ite_eq_right (fun h => h2 h.1)]
    exact sub_le_self _ he
  rw [ite_eq_right hs]
  cases hl : highLower L rx i with
  | true => rw [countCorrection,ite_eq_left hl]
  | false =>
    rw [strict_upper_correction L rx hw (full _) hi hl hpos]
    have hh := spoke_nonpositive L rx i hi full
    split <;> linarith only [he,hh (inactive_upper L rx hi hl hs)]

variable {L rx}
local notation "𝒵" => fundedRequests L p q t l w

/-- Unweighted cost still owed after the formal spoke contribution. -/
def localRemainder (rx : RationalData x) (H : (𝒵).Selection) (a : Fin L.m → ℝ)
    (i : Fin L.m) :=
  if highSingle L i then assignedTail rx H a i - componentFees L i - 0.000000200
  else pricedRemainder rx H a i

def denseRemainder (rx : RationalData x) (H : (𝒵).Selection) (a : Fin L.m → ℝ)
    (i : Fin L.m) := localRemainder rx H a i + activeAmount L rx i

theorem selected_multi_net (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    {i : Fin L.m} (hs : i ∈ activeSpokes L rx) (hm : 2 ≤ (L.step i).increase (L.site i)) :
    countedSiteCost L rx p q t l i +
      (H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i -
        siteGain L rx i (t i) (q i)) - H.fixed E i ≤ denseRemainder rx H a i := by
  obtain ⟨hi,hz,_⟩ := (mem_filter.mp hs).2
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hi.1
  have hu : ¬upperPair L rx i := fun h => by have := h.2.2.2.1; omega
  have h := suppressed_site_net H E ha full hp hq ht hw i
  rw [suppressedRemainder,ite_eq_right hk.not_gt,ite_eq_left hi,residualHigh] at h
  have hb := upper_reserve L rx (baseLarge_spec L rx hl) i hz
  rw [baseLarge_eq L rx hl (fun hh => hh.2.2.2 hm)] at hb
  have hc := ordinary_spoke_gap L rx hw secondary full i hi hz (.inl hm)
  have hd := counted_tail_paid H hl hw a hi hu
  rw [multiTail] at hd
  have hn : ¬lowPairUsed L i := fun h => hk.not_gt h.1
  rw [denseRemainder,localRemainder,ite_eq_left hi,activeAmount,ite_eq_left hs,
    H.net_without_mate ha hu,countedSiteCost,siteGain,ite_eq_right hn,assignedGain,ite_eq_right hu]
  linarith only [h,hb,hc,hd,(count_reserve L rx full hl hi).2,mul_nonneg gamma_nn (ha i).1,assignedSurplus_nn L rx i,secondSurplus_nn L i]

theorem dense_site_net (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x) (i : Fin L.m) :
    countedSiteCost L rx p q t l i +
      (H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i -
        siteGain L rx i (t i) (q i)) - H.fixed E i ≤ denseRemainder rx H a i := by
  by_cases hm : i ∈ activeSpokes L rx ∧ 2 ≤ (L.step i).increase (L.site i)
  · exact selected_multi_net H E ha full hp hq ht hl hw secondary hm.1 hm.2
  refine (priced_site_net H E ha full hp hq ht hl hw secondary i).trans ?_
  rw [denseRemainder,localRemainder]
  by_cases hi : highSingle L i
  · have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hi.1
    have hn : ¬lowPairUsed L i := fun h => hk.not_gt h.1
    rw [ite_eq_left hi,pricedRemainder,ite_eq_right hn,countedRemainder,ite_eq_right hk.not_gt,
      ite_eq_left hi]
    linarith only [dense_correction L rx hw full hi (positive i) (l i) hm]
  have hs : i ∉ activeSpokes L rx := fun h => hi (mem_filter.mp h).2.1
  rw [ite_eq_right hi,activeAmount,ite_eq_right hs,add_zero]

theorem dense_site_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x)
    {T : Finset (Label (n+1))} (W : Realized L T) {exceptional : Fin L.m → ℝ}
    (budget : ∀ i, L.price i * denseRemainder rx H a i ≤ spendable W i + exceptional i)
    (i : Fin L.m) :
    L.price i * (countedSiteCost L rx p q t l i +
      (H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i -
        siteGain L rx i (t i) (q i)) - H.fixed E i) ≤ spendable W i + exceptional i :=
  (mul_le_mul_of_nonneg_left (dense_site_net H E ha full hp hq ht hl hw secondary positive i)
    (sitePrice_nonneg L i)).trans (budget i)

theorem dense_rest (H : (𝒵).Selection) (a : Fin L.m → ℝ)
    {T : Finset (Label (n+1))} (W : Realized L T) (i : Fin L.m) :
    rest rx W (denseRemainder rx H a) i = L.price i * localRemainder rx H a i -
      if i ∈ activeSpokes L rx then 0 else spendable W i := by
  rw [Discount.rest,denseRemainder,mul_add,activeAmount_eq,Discount.payment]
  split <;> ring

end Reservations.Assembly
