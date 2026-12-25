import Reservations.SiteHighBonus
import Reservations.SiteHeadAssigned
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The actual site balance after cancellation of directional payments (§§8,12) -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2450000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def restorationBill (i : Fin L.m) :=
  (gamma:ℝ)*(HeadT1.rootOrRestore x (Fin.last n) (L.U i) +
    HeadT1.rootOrRestore x (Fin.last n) (L.V i))

def highRemainder (i : Fin L.m) (t l w : ℝ) :=
  residualHigh L rx i l w + highGain L rx i t +
    (restorationBill L i - highRestoration L rx i)

theorem no_incoming_outside (Z : SiteRequests L) {i : Fin L.m}
    (hz : (k0:ℝ) ≤ (L.trial i).z) (h : ¬highSingle L i) :
    Z.headNet i = restorationBill L i - Z.ordinary i := by
  have he (U : Piece (n+1)) : Z.incoming i U = 0 := by
    simp [incoming,h,hz.not_gt]
  rw [headNet,headAdd,headAdd,he,he,HeadSite.surcharge,HeadSite.surcharge]
  simp only [lt_self_iff_false,ite_false,mul_zero,add_zero,restorationBill,mul_add]

theorem high_incoming (Z : SiteRequests L) {i : Fin L.m} (hi : highSingle L i) :
    Z.headNet i ≤ restorationBill L i +
      (chi:ℝ)*max 0 (HeadSite.halfExtra (smallEx L i)) - Z.ordinary i := by
  have hp := high_pair L i hi
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hi.1
  have he : Z.incoming i (largerEnd L i) = 0 := by
    simp [incoming,hk.not_gt,hp.ne.symm]
  have hh : Grid.excess x (smallerEnd L i) = smallEx L i :=
    endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i)
  have hn : (0:ℝ) ≤ chi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ chi)
  have hs : HeadSite.surcharge (Grid.excess x (smallerEnd L i))
      (Z.incoming i (smallerEnd L i)) +
      HeadSite.surcharge (Grid.excess x (largerEnd L i))
      (Z.incoming i (largerEnd L i)) ≤ max 0 (HeadSite.halfExtra (smallEx L i)) := by
    rw [hh,he,HeadSite.surcharge,HeadSite.surcharge,ite_eq_right (lt_irrefl (0:ℝ)),add_zero]
    split
    · exact le_rfl
    exact le_max_left ..
  let f := fun U => HeadSite.surcharge (Grid.excess x U) (Z.incoming i U)
  have hsum : f (L.U i) + f (L.V i) ≤ max 0 (HeadSite.halfExtra (smallEx L i)) := by
    change f (smallerEnd L i) + f (largerEnd L i) ≤ _ at hs
    unfold smallerEnd largerEnd at hs
    split at hs
    · exact hs
    rw [add_comm]
    exact hs
  unfold f at hsum
  rw [headNet,headAdd,headAdd,restorationBill]
  linarith only [mul_le_mul_of_nonneg_left hsum hn]

variable {L} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {C : ChildTrees D}

local notation "𝒵" => fundedRequests L p q t l w

theorem high_net_actual (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ht : HighDirections L t) {i : Fin L.m} (hi : highSingle L i) :
    discountedSiteCost L rx p q t l i + (𝒵).headNet i - H.fixed E i ≤
      highRemainder L rx i (t i) (l i) (w i) := by
  rw [highRemainder]
  linarith only [high_bonus_settlement rx H E ht hi,high_incoming L (𝒵) hi]

theorem high_two_actual (H : (𝒵).Selection) (E : H.plan.Placed C)
    {i : Fin L.m} (hz : (fH:ℝ) ≤ (L.trial i).z) (hy : largeEx L i ≤ (y:ℝ)) :
    discountedSiteCost L rx p q t l i + (𝒵).headNet i - H.fixed E i ≤
      restorationBill L i := by
  have hh : ¬highSingle L i := fun h => hy.not_gt h.2
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hz
  rw [discountedSiteCost,siteReturn,ite_eq_right hh,no_incoming_outside L (𝒵) hk hh]
  linarith only [high_two_covered rx p q t l w hz hy,H.fixed_nn E i]

theorem medium_net_actual (H : (𝒵).Selection) (E : H.plan.Placed C)
    {i : Fin L.m} (hi : isMedium L i) :
    discountedSiteCost L rx p q t l i + (𝒵).headNet i - H.fixed E i ≤
      restorationBill L i - (gamma:ℝ)*smallEx L i/2 - componentFees L i := by
  have hh : ¬ highSingle L i := fun h => hi.2.not_ge h.1
  have he : (𝒵).pool i (smallerEnd L i) = p i := by
    simp only [fundedRequests,withLargePool,hh,false_and,ite_false,allContactPool,
      contactPool,ite_eq_right hi.1.not_gt,ite_true]
  have hb : p i ≤ (𝒵).total i := by
    rw [← he,total_eq]
    apply le_add_of_le_of_nonneg _ (le_max_left ..)
    have h := (smallerEnd_spec L i).1
    rcases mem_insert.mp h with h|h
    · rw [h]
      exact le_add_of_le_of_nonneg (le_max_right ..) (le_max_left ..)
    rw [mem_singleton.mp h]
    exact le_add_of_nonneg_of_le (le_max_left ..) (le_max_right ..)
  rw [discountedSiteCost,siteReturn,ite_eq_right hh,no_incoming_outside L (𝒵) hi.1 hh,
    lowerNetSiteCost,ite_eq_right hh,allSiteCost,ite_eq_right hi.1.not_gt,ite_eq_left hi.2,
    SiteRequests.ordinary,componentFees]
  linarith only [mul_le_mul_of_nonneg_left hb gamma_nn,mul_nonneg gamma_nn ((𝒵).inTotal_nn i),
    Paths.Global.improvement_nn L i,H.fixed_nn E i]

end Reservations.Assembly
