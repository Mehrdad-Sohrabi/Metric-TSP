import Reservations.ProposalTodayLeak
import Reservations.ProposalTodayAccount
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# From birth charges to site charges for the omitted witnesses

Each original end has exactly one removal site. Its leak charge,
paid at formation, fits the smaller of the two available bounds at
that site. The transfer keeps the signed adjustment for actual volume.
-/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 5200000
set_option maxRecDepth 8300
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "𝔹" => selectedList hc hx C ht en (𝕀) (𝕓)
local notation "𝕁" => residual hc hx C ht en (𝕀) (𝕓) (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P
local notation "ℓ" => lossAt hc hx C ht en (𝕀) (𝕓) P
local notation "δ" => leakBill hc hx C ht en m a P

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en) (ha : ∀ U ∈ ((provided (ProjectionBound.band c x s hs) hx)).removals, a U ∈ Set.Icc (0:ℝ) 1)


local notation "𝕐" => rateMap (L:=𝕃) (leakAllowance hx 𝕃 m a)

def siteAdjustment (i : Fin (𝕃).m) (U : Piece (n+1)) :=
  (gamma:ℝ)*leakAllowance hx 𝕃 m a i U + changeAt C 𝕃 en m a U

def siteAdjustments :=
  atSites 𝕃 (fun i =>
    siteAdjustment hx C en m a i ((𝕃).U i) + siteAdjustment hx C en m a i ((𝕃).V i))

include ok ha in
theorem fees_arrive :
    (∑ P : (𝔇).Region, P.price * leakBill hc hx C ht en m a P) ≤
      ∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U * ((gamma:ℝ)*𝕐 U) := by
  let f (U : Piece (n+1)) := if U ∈ (𝕃).removals then headCoeff*𝕐 U else 0
  have hu : univ ∉ (𝕃).removals := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (member_info (child_info hc _ ((𝕃).removal_parent i hi)).1).2 rfl
  have hb : (∑ U ∈ members c ∩ (𝕃).removals, birth hc (𝔇).u U * (headCoeff*𝕐 U)) =
      ∑ P : (𝔇).Region, P.price * f P.P := by
    rw [← sum_birth hc (𝔇) f (by simp [f,hu]),← filter_mem_eq_inter,sum_filter]
    exact sum_congr rfl fun U _ => by simp only [f,mul_ite,mul_zero]
  refine le_trans (b:=∑ P : (𝔇).Region, P.price * f P.P) ?_ ?_
  · exact sum_le_sum fun P _ => mul_le_mul_of_nonneg_left
      (leak_ceiling hc hx C ht en m a P ok ha) ((𝔇).positive P.level).le
  rw [← hb]
  refine sum_le_sum fun U hU => ?_
  obtain ⟨hu,hm⟩ := mem_inter.mp hU
  have hk := (prices_nn hc (shift_ok (𝔇)) hu).2.2.1
  have hp : 0 < (rho:ℝ) := by norm_num [rho]
  have hl : (mu:ℝ)*birth hc (𝔇).u U ≤ arrival hc (𝔇).u U :=
    sub_nonneg.mp (by simpa only [zero_mul] using ((le_div_iff₀ hp).mp hk))
  have hh := mul_le_mul_of_nonneg_right hl (mul_nonneg gamma_nn (leak_allow_nn hx m a hm))
  unfold headCoeff
  linarith only [hh]

include ok ha in
theorem fees_at_sites :
    (∑ P : (𝔇).Region, P.price * leakBill hc hx C ht en m a P) +
      changeTotal hc hx C en m a ≤ siteAdjustments hx C en m a := by
  refine (add_le_add (fees_arrive hc hx C ht en m a ok ha)
    (le_refl (changeTotal hc hx C en m a))).trans ?_
  rw [changeTotal,← sum_add_distrib]
  simp_rw [← mul_add]
  rw [(𝕃).sum_removed hc,siteAdjustments,atSites]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [rateMap_eq _ i (U:=(𝕃).U i) (mem_insert_self _ _),
      rateMap_eq _ i (U:=(𝕃).V i) (mem_insert_of_mem (mem_singleton_self _))]
  rfl
def openTotal :=
  (∑ P : (𝔇).Region, P.price * openBill hc hx C ht en m a P) - (poleCost:ℝ)*precision

include ok ha in
theorem to_sites :
    sumHeads hc hx C ht en m a + changeTotal hc hx C en m a ≤
      openTotal hc hx C ht en m a + siteAdjustments hx C en m a := by
  rw [sumHeads,openTotal]
  simp only [mul_add,sum_add_distrib]
  linarith only [fees_at_sites hc hx C ht en m a ok ha]

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.to_sites
