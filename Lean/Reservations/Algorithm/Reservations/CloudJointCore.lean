import Reservations.CloudJointMarker
import Reservations.SiteNextEndpoint
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Joint contact prices with the concentration credit kept row by row.
Every choice of packed rows retains its full local refunds. -/
noncomputable section
namespace Reservations.Manuscript.Sparse
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes Matching
set_option maxHeartbeats 1600000
set_option maxRecDepth 10800

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ} {i : Fin L.m}

/-- The actual bill is needed only for these two consequences. -/
structure Prices (W : Realized L T) (pay : Fin L.m → ℝ) : Prop where
  pending : ∀ i, 0 < pay i → pendingSite W i
  tight : ∀ i, 0 < pay i → Mate.Tight W pay i

variable {C : ChildTrees d} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {far : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

theorem prices (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L far) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hw : WitnessDirections L w)
    (support : ∀ i, 0 < pay i → pendingSite W i)
    (bound : ∀ i, pay i + 18.55 * Early.funds L i ≤
      Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i +
        L.price i * siteReserve L i - 14.55 * shareAt W i) :
    Prices W pay := by
  refine ⟨support,?_⟩
  intro i hi
  obtain ⟨_,_,good,_,high,small⟩ := support i hi
  exact Mate.tight W hc hT good high small
    ((bound i).trans (actual_far_price H E W hc hT ha full hq ht hw good))

def residual (L : d.Schedules hx) (pay : Fin L.m → ℝ) (A : Finset (Fin L.m)) :=
  (A.filter fun i => boost L i < pay i).filter fun i => ¬plainSplit L i

theorem net_bound (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (P : Prices W pay) (A : Finset (Fin L.m)) :
    (∑ i ∈ A.filter (fun i => boost L i < pay i), (pay i - boost L i)) ≤
      (∑ i ∈ residual L pay A, (pay i - boost L i)) + 15.74 * tourRoom W := by
  let B := A.filter fun i => boost L i < pay i
  let M := (B.filter fun i => ¬orientedSplit L i).filter fun i =>
    Nonempty (Marker.Trace L i 0.025)
  have pos (i) (hi : i ∈ B) : 0 < pay i :=
    (boost_nn L i).trans_lt (mem_filter.mp hi).2
  have early : (∑ i ∈ B.filter (orientedSplit L), (pay i - boost L i)) ≤
      10.04 * tourRoom W := by
    refine le_trans ?_ (Orient.weighted_retained W hc hT full hn unit pay)
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨mem,_,good⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,pos i mem,P.tight i (pos i mem),good⟩,
        (mem_filter.mp mem).2⟩
    exact fun _ hi _ => sub_nonneg.mpr (mem_filter.mp hi).2.le
  have obs : ∀ i ∈ M, Marker.Trace L i 0.025 :=
    fun _ hi => Classical.choice (mem_filter.mp hi).2
  have price : ∀ i ∈ M, Mate.Tight W pay i :=
    fun i hi => P.tight i (pos i (mem_filter.mp (mem_filter.mp hi).1).1)
  have off : ∀ i ∈ M, ¬Orient.possible L i := fun i hi ready =>
    (mem_filter.mp (mem_filter.mp hi).1).2 ⟨(obs i hi).good,ready⟩
  have late : (∑ i ∈ M, (pay i - boost L i)) ≤ 5.70 * tourRoom W := by
    have paid := Marker.exclusive_budget hc hT full hn unit price obs off
      (fun i hi => (pos i (mem_filter.mp (mem_filter.mp hi).1).1).le)
    refine le_trans ?_ paid
    exact sum_le_sum fun i _ => sub_le_self _ (boost_nn L i)
  have h := split_cost B (fun i => pay i - boost L i) (orientedSplit L)
    (fun i => Nonempty (Marker.Trace L i 0.025)) early late
  rw [show 10.04 * tourRoom W + 5.70 * tourRoom W = 15.74 * tourRoom W by ring] at h
  refine h.trans (add_le_add (le_of_eq (sum_congr ?_ (fun _ _ => rfl))) le_rfl)
  ext i
  exact ⟨fun hi => mem_filter.mpr (mem_filter.mp hi),fun hi => mem_filter.mpr (mem_filter.mp hi)⟩

/-- The signed shortage holds simultaneously for all packs. Both refunds
on a packed row are kept in full. -/
def Shortage (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
    (full : ∀ R, (L.localPlan R).Full)
    (H : (𝒵).Selection) (far : Fin L.m → ℝ) (extra : ℝ) (pay : Fin L.m → ℝ)
    (regional : ℝ) : Prop :=
  ∀ S r, Packed W rx H far full S r →
    extra + postSpokeRoom W hc + (6.11*tourRoom W - r*offerGain W) +
      (∑ i ∈ S, 18.55 * Early.Concentration.funds L i) + (∑ i ∈ S, sideReceipt L i) +
      firstReturns hc d (HeadSite.childReturn L) + (poleCost:ℝ)*precision +
      (∑ i ∈ Sᶜ, max 0 (boost L i - pay i)) <
    (∑ i ∈ residual L pay Sᶜ, (pay i - boost L i)) + regional

theorem shortage (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    {H : (𝒵).Selection} {extra regional : ℝ} (P : Prices W pay)
    (bad : UnfundedSites W hc rx full H far extra pay regional) :
    Shortage W hc rx full H far extra pay regional := by
  intro S r pack
  have h := bad S r pack
  rw [remainingSites] at h
  have hi := h.trans_le (add_le_add (min_le_left ..) le_rfl)
  have credit : (∑ i, boost L i) =
      18.55 * (Early.Concentration.credit L - Early.credit L) := by
    rw [Early.Concentration.credit,Early.credit,← sum_sub_distrib,mul_sum]
    rfl
  have kept : (∑ i ∈ S, 18.55 * Early.Concentration.funds L i) =
      (∑ i ∈ S, 18.55 * Early.funds L i) + (∑ i ∈ S, boost L i) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [boost]; ring
  linarith only [hi,credit,kept,sum_add_sum_compl S (boost L),
    signed_sum Sᶜ pay (boost L) (pendingSite W) P.pending,net_bound hc hT full hn unit P Sᶜ]

theorem uncovered {hc : IsMetric c} {full : ∀ R, (L.localPlan R).Full}
    {H : (𝒵).Selection} {extra regional : ℝ}
    (bad : Shortage W hc rx full H far extra pay regional) :
    extra + postSpokeRoom W hc + 6.11*tourRoom W +
      firstReturns hc d (HeadSite.childReturn L) + (poleCost:ℝ)*precision +
      (∑ i, max 0 (boost L i - pay i)) <
    (∑ i ∈ residual L pay univ, (pay i - boost L i)) + regional := by
  simpa only [zero_mul,sub_zero,sum_empty,add_zero,compl_empty] using bad ∅ 0 .empty

end Reservations.Manuscript.Sparse
#print axioms Reservations.Manuscript.Sparse.net_bound
#print axioms Reservations.Manuscript.Sparse.shortage
