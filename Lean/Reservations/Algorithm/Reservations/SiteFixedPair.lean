import Reservations.SiteFixedUpgrade
import Reservations.JointStopped
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Simultaneous upgrade on the two assigned members (§12)
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Discount
set_option maxHeartbeats 1000000
set_option maxRecDepth 3300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {a : Fin L.m → ℝ}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {T : Finset (Label (n+1))}
local notation "𝒵" => fundedRequests L p q t l w

def actualPrice (rx : RationalData x) (H : (𝒵).Selection) (E : H.plan.Placed C)
    (a : Fin L.m → ℝ) (i : Fin L.m) :=
  countedSiteCost L rx p q t l i +
    (H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i -
      siteGain L rx i (t i) (q i) - H.stoppedRefund rx a i) - H.fixed E i

theorem actualPrice_le (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (secondary : SecondaryPaid L rx w)
    (positive : ∀ i, 0 < (L.trial i).x) (i : Fin L.m) :
    actualPrice rx H E a i ≤ stoppedRemainder rx H a i := by
  rw [actualPrice,stoppedRemainder]
  linarith only [dense_site_net H E ha full hp hq ht hl hw secondary positive i]

theorem low_assigned_mass (hq : LowDirections L rx q) {i : Fin L.m}
    (hz : (L.trial i).z < (k0:ℝ)) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends)
    (hh : (L.localPlan (L.site i)).hasLow (L.step i) U = true) : 0.65 ≤ q i U := by
  rcases ((hq i).2 hz).1 U hu with ⟨_,h⟩|⟨_,_,_,hp,_⟩
  · simp [hasLow,h] at hh
  have ha := Grid.sc_le (by decide +kernel : 65/100 ≤ Sites.aStar)
  push_cast at ha
  linarith only [ha,hp]

theorem fixed_two (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (hq : LowDirections L rx q) {i : Fin L.m} (hi : lowPairUsed L i) (hp : L.Principal i) :
    L.price i * (2*(Sites.σ:ℝ) - 0.0002 - H.fixed E i) ≤ 0.30 * localFunds W i := by
  have one {U : Piece (n+1)} (hu : U ∈ (L.step i).ends)
      (hh : (L.localPlan (L.site i)).hasLow (L.step i) U = true) :
      ∃ j : (𝒵).At i, j.val = some U ∧ L.price i * ((Sites.σ:ℝ) - 0.0001 -
        assignedCredit C L (E.edge ⟨i,j⟩)) ≤ 0.15 * localFunds W i := by
    have hm : 0.65 ≤ (𝒵).pool i U := by
      rw [low_pool_eq _ _ _ _ _ hi.1]
      exact low_assigned_mass hq hi.1 hu hh
    let j : (𝒵).At i := ⟨some U,hu,lt_of_lt_of_le (by norm_num) hm⟩
    exact ⟨j,rfl,E.upgrade W hc hT ⟨i,j⟩ hp hi.1 (hm.trans (H.link_bound ⟨i,j⟩).2)⟩
  obtain ⟨j,hj,hj'⟩ := one (smallerEnd_spec L i).1 hi.2.2.1
  obtain ⟨k,hk,hk'⟩ := one (largerEnd_spec L i).1 hi.2.2.2
  have hne : j ≠ k := fun h => smaller_ne_larger L i
    (Option.some.inj (hj.symm.trans ((congrArg Subtype.val h).trans hk)))
  have two : (∑ a ∈ ({j,k} : Finset ((𝒵).At i)), assignedCredit C L (E.edge ⟨i,a⟩)) ≤
      H.fixed E i := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro a _ _
    have hh := H.link_bound ⟨i,a⟩
    exact (mul_nonneg sigma_nn ((𝒵).mass_pos ⟨i,a⟩).le).trans (E.fixed_floor ⟨i,a⟩ hh.1 hh.2)
  rw [sum_pair hne] at two
  linarith only [hj',hk',mul_le_mul_of_nonneg_left two (sitePrice_nonneg L i)]

theorem low_open_fixed (hq : LowDirections L rx q)
    {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ)) :
    discountedSiteCost L rx p q t l i ≤ (𝒵).ordinary i +
      (lowFixed L rx i (L.U i) + lowFixed L rx i (L.V i)) + residualLow L rx i (q i) := by
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have h1 := low_gross_paid p t l w hq hz hu
  have h2 := low_gross_paid p t l w hq hz hv
  have h : q i (L.U i) + q i (L.V i) ≤ (𝒵).total i := by
    rw [total_eq,low_pool_eq _ _ _ _ _ hz,low_pool_eq _ _ _ _ _ hz]
    exact le_add_of_le_of_nonneg (add_le_add (le_max_right ..) (le_max_right ..)) (le_max_left ..)
  have hh : ¬ highSingle L i := fun h => hz.not_ge (Incidence.paperPolicy.ordered'.trans h.1)
  rw [discountedSiteCost,siteReturn,ite_eq_right hh,lowerNetSiteCost,ite_eq_right hh,
    allSiteCost,ite_eq_left hz,SiteRequests.ordinary,inTotal]
  unfold residualLow lowPending lowRow lowContactCost lowBase
  dsimp only
  rw [show (L.step i).U = L.U i from rfl,show (L.step i).V = L.V i from rfl]
  linarith only [h1,h2,mul_le_mul_of_nonneg_left h gamma_nn]
end Reservations.Assembly
