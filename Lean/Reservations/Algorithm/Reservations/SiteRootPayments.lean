import Reservations.SiteRootArrivals
import Reservations.SiteRootClear
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The two orientations of every cleared attachment
On an edge between two removed cells the losses at a root endpoint
are cancelled by the deleted arrivals at the other end. Both have
the same original price. No degree bound is needed at either endpoint.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Bands
set_option maxHeartbeats 4300000
set_option maxRecDepth 5000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} (C : ChildTrees d)
  {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c) (root : Fin n)

theorem swap (p q : Piece n → Prop) :
    (∑ U ∈ members c, arrival hc d.u U *
        ((if p U then (1:ℝ) else 0) * atChild C (fun _ => q) U)) =
    (∑ U ∈ members c, arrival hc d.u U *
        ((if q U then (1:ℝ) else 0) * atChild C (fun _ => p) U)) := by
  rw [edge_sum,edge_sum]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  rw [add_comm]
  simp only [ite_mul,one_mul,zero_mul,← ite_and,and_comm]

theorem inbound_other (U : Piece n) :
    inbound C U - outbound C L U = atChild C (fun _ V => V ∈ L.removals) U := by
  unfold inbound outbound atChild
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  let A := adjOf C j
  change edgeCredit U A _ - edgeCredit U A (fun V => V ∈ (L.localPlan A.parent).final) = edgeCredit U A _
  simp only [edgeCredit,and_true,L.final_iff_not_removed A.left,L.final_iff_not_removed A.right]
  by_cases hu : A.U ∈ L.removals <;> by_cases hv : A.V ∈ L.removals <;>
    simp [hu,hv] <;> ring

def clearingOffset (U : Piece n) :=
  if root ∈ U then inbound C U - outbound C L U else -blocked C L root U

theorem neutral :
    ∑ U ∈ members c ∩ L.removals, arrival hc d.u U * clearingOffset C L root U = 0 := by
  have he := swap C hc (barred L root) (· ∈ L.removals)
  rw [← filter_mem_eq_inter,sum_filter]
  refine Eq.trans ?_ (sub_eq_zero.mpr he)
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun U _ => ?_
  rw [clearingOffset,inbound_other]
  by_cases hr : root ∈ U
  · have h0 := blocked_zero C L root hr
    unfold blocked at h0
    rw [h0]
    by_cases hm : U ∈ L.removals <;> simp [barred,hm,hr]
  by_cases hm : U ∈ L.removals <;> simp [barred,hm,hr,blocked]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.neutral

end

/-!
# The supplementary ledger using the exact amount cleared
Only the charged root members and their incident volume differ
from the unrefined ledger. The actual paid directions, thresholds
and all surviving-parent matrix calculations are unchanged.
-/
noncomputable section
namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite
set_option maxHeartbeats 4700000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕄" => HeadT1.bestSplit 𝕃
local notation "𝔼" => everyEdge (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "W" => siteWeights C 𝕃 hc ht (T := K₀) 𝕣
local notation "𝔻" => site_secondCost 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣
local notation "𝕏" => rootNeed 𝕟 C 𝕃 hc ht (T := K₀) 𝕣

def rootChargeAt (β : ℝ) : ℝ :=
  siteHeadCharge (s := s) (hs := hs) hc hx ((𝕃).mixedScore 𝕄) 𝕏 β

def rootChange (U : Piece (n+1)) :=
  (gamma:ℝ) * rootOpening C 𝕃 hc 𝕣 U +
    (gamma:ℝ)*rho*(skipped hc (𝔇).u U)*(live C 𝕃 𝕣 U/2)

def rootBalance (β : ℝ) :=
  (∑ P : (𝔇).Region, P.price * siteDelta 𝕟 C 𝕃 hc ht (T := K₀) P) -
  (∑ U ∈ Grid.active hc (𝔇).u (𝕃).removals,
        ownRoom (x := x) (s := s) (hs := hs) hc U) +
  (∑ U ∈ members c ∩ (𝕃).removals, rootChange hc hx C U) -
  (poleCost:ℝ)*(3/2-β+precision)

theorem root_charge_bound (β : ℝ) :
    rootChargeAt hc hx C ht β - atSites 𝕃 (memberBill 𝕃) ≤
      rootBalance hc hx C ht β + (R:ℝ)*(𝕃).art := by
  refine (site_account (s := s) (hs := hs) hc hx 𝕏 β).trans ?_
  have h := live_reached_payment 𝕟 C 𝕃 hc ht (T := K₀) 𝕣
  change _ ≤ HeadPole.headCoeff * ((𝕃).exterior + ∑ P : (𝔇).Region, P.price * 𝔻 P) +
      (∑ U ∈ members c, skipDue (s := s) (hs := hs) hc hx U) +
      (∑ U ∈ members c ∩ (𝕃).removals, liveReturn C 𝕃 hc 𝕣 U) +
      HeadPole.contCoeff * (𝕃).sumFinal shiftPay at h
  unfold rootBalance rootNeed
  rw [site_delta_sum]
  simp only [rootChange,liveReturn,sum_add_distrib,← mul_sum] at h ⊢
  linarith only [h]

theorem root_rows {ε : ℝ} (he : 0 < ε) :
    ∃ tab, SiteNeedOpen hc hx C ht hn2 tab ∧
      ∀ β, headAt hc 𝕃 tab ((𝕃).mixedScore 𝕄) β ≤ rootChargeAt hc hx C ht β + (gamma:ℝ)*ε := by
  obtain ⟨tab,need,price⟩ := site_head_rows hc hx C ht hn2
    (root_bound 𝕟 C 𝕃 hc ht 𝕣 hn2 ht) he
  exact ⟨tab,need,price _⟩

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.root_charge_bound
#print axioms Reservations.Review.Initial.root_rows

end

/-!
# Separating live income and cancelling both charged orientations
The correction at a removed root member uses its exact incident
volume. Symmetry of the two orientations cancels every surplus
against a deleted arrival. Four units remain for credited directions.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod HeadT1
open scoped Classical
set_option maxHeartbeats 3800000
set_option maxRecDepth 5400

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (m : Piece (n+1) → ℝ)
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d hx
local notation "W" => siteWeights C L hc hK (T := T) 𝕣
local notation "Δ" => siteDelta hn C L hc hK (T := T)


def LiveCredit : Prop :=
  ∀ U ∈ L.removals, 0 ≤ m U ∧ m U ≤ live C L 𝕣 U ∧
    (m U = 0 ∨ ordinaryRange (Grid.excess x U) (m U))

def liveDebit (U : Piece (n+1)) :=
  headCoeff*(live C L 𝕣 U-m U/2)+surcharge (Grid.excess x U) (m U)

def clearedNet (U : Piece (n+1)) :=
  (gamma:ℝ)*(if 𝕣 ∈ U then -4 else restore (Grid.excess x U) - outbound C L U - m U/2) +
    (chi:ℝ)*surcharge (Grid.excess x U) (m U)

theorem cleared_transfer (ok : LiveCredit C L m) {U : Piece (n+1)}
    (hU : U ∈ members c ∩ L.removals) :
    birth hc d.u U * liveDebit C L m U + ((gamma:ℝ)*rootOpening C L hc 𝕣 U +
      (gamma:ℝ)*rho*skipped hc d.u U*(live C L 𝕣 U/2)) ≤
      arrival hc d.u U * clearedNet C L m U +
      (gamma:ℝ)*(arrival hc d.u U * clearingOffset C L 𝕣 U) := by
  obtain ⟨hu,hm⟩ := mem_inter.mp hU
  obtain ⟨_,hb,hk,_⟩ := prices_nn hc (shift_ok d) hu
  have h := arrival_transfer (e := Grid.excess x U)
    (r := rootSpending C 𝕣 U + live C L 𝕣 U - inbound C U)
    (w := outbound C L U) hb hk (live_nn C L 𝕣 U) (ok U hm).2.1
    (birth_price hc (shift_ok d) hu)
  unfold liveDebit rootOpening clearedNet clearingOffset
  by_cases hr : 𝕣 ∈ U
  · have h0 : live C L 𝕣 U = 0 := ite_eq_left hr
    have hm' : m U = 0 := ((ok U hm).2.1.trans_eq h0).antisymm (ok U hm).1
    simp only [rootSpending,hr,↓reduceIte,h0,hm'] at h ⊢
    linarith only [h]
  have hi := incident_eq C L 𝕣 hr
  rw [← hi] at h ⊢
  simp only [rootSpending,hr,↓reduceIte] at h ⊢
  linarith only [h]

theorem live_delta (ok : LiveCredit C L m) (P : d.Region) (ha : P.P ∈ L.removals) :
    Δ P ≤ liveDebit C L m P.P := by
  obtain ⟨hm,hm',he⟩ := ok P.P ha
  have hs : 0 ≤ savings L P := sum_nonneg fun U _ => saved_nn (P.outer_nn hx U) _
  by_cases hr : 𝕣 ∈ P.P
  · exact (root_delta hn C L hc hK P hr).trans (add_nonneg
      (mul_nonneg head_nn (by linarith only [hm,hm'])) (surcharge_nn _ _))
  rcases hm.eq_or_lt with h|h
  · rw [liveDebit,← h,surcharge,ite_eq_right (lt_irrefl _),zero_div,sub_zero,add_zero]
    exact (live_full hn C L hc hK P ha).trans (sub_le_self _ hs)
  have hg := he.resolve_left h.ne'
  unfold liveDebit
  rw [surcharge,ite_eq_left h]
  refine (live_half hn C L hc hK P hr ha hm' hg).trans ?_
  exact (sub_le_self _ hs).trans (add_le_add le_rfl (le_max_right _ _))

theorem live_sum_delta (ok : LiveCredit C L m) :
    (∑ P : d.Region, P.price * Δ P) ≤
    (∑ P : d.Region, P.price * surviving hn C L hc hK (T := T) P) +
    (∑ U ∈ members c ∩ L.removals, birth hc d.u U * liveDebit C L m U) := by
  let f (U : Piece (n+1)) := if U ∈ L.removals then liveDebit C L m U else 0
  have hu : univ ∉ L.removals := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (member_info (child_info hc _ (L.removal_parent i hi)).1).2 rfl
  have hb : (∑ U ∈ members c ∩ L.removals, birth hc d.u U * liveDebit C L m U) =
      ∑ P : d.Region, P.price * f P.P := by
    rw [← sum_birth hc d f (by simp [f,hu]),← filter_mem_eq_inter,sum_filter]
    exact sum_congr rfl fun U _ => by simp only [f,mul_ite,mul_zero]
  rw [hb,← sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive P.level).le
  unfold surviving f
  split
  · rename_i ha
    rw [zero_add]
    exact live_delta hn C L hc hK m ok P ha
  rw [add_zero]

end Reservations.Laminar.HeadSite

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
open Laminar.HeadSite
set_option maxHeartbeats 4200000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n

theorem root_surviving {m : Piece (n+1) → ℝ} (ok : LiveCredit C 𝕃 m) (β : ℝ) :
    rootBalance hc hx C ht β ≤ survivingBalance hc hx C ht β +
      (∑ U ∈ members c ∩ (𝕃).removals, arrival hc (𝔇).u U * clearedNet C 𝕃 m U) := by
  have h₁ := live_sum_delta 𝕟 C 𝕃 hc ht (T := K₀) m ok
  have h₂ := sum_le_sum (s := members c ∩ (𝕃).removals)
    fun _ hU => cleared_transfer C 𝕃 hc m ok hU
  conv_rhs at h₂ => rw [sum_add_distrib,← mul_sum,neutral,mul_zero,add_zero]
  rw [sum_add_distrib] at h₂
  unfold rootBalance survivingBalance rootChange
  linarith only [h₁,h₂]

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.root_surviving

end

/-!
# The site prices after cancellation of all removed root members
At a removed root the assignment uses at most three units including
both directions. Thus its cleared charge is paid out of the four
available units with no restoration or mixed charge at the root.
-/
noncomputable section
namespace Reservations.Assembly.SiteRequests
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar
open Laminar.HeadSite
set_option maxHeartbeats 3900000
set_option maxRecDepth 5600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} (Z : SiteRequests L) {C : ChildTrees d}

def liveTarget (U : Piece (n+1)) : ℝ :=
  if Fin.last n ∈ U then 0 else Z.targetAt U

def rootAdd (i : Fin L.m) (U : Piece (n+1)) : ℝ :=
  if Fin.last n ∈ U then 0 else Z.headAdd i U

def rootNet (i : Fin L.m) := Z.rootAdd i (L.U i) + Z.rootAdd i (L.V i) - Z.ordinary i

variable {Z}
namespace Selection
variable (H : Z.Selection) (E : H.plan.Placed C)

theorem liveValid (E : H.plan.Placed C) : LiveCredit C L Z.liveTarget := by
  intro U hu
  unfold liveTarget
  split
  · exact ⟨le_rfl,live_nn C L _ _,.inl rfl⟩
  rename_i hr
  obtain ⟨h₀,_,hh⟩ := H.targetValid E U hu
  refine ⟨h₀,?_,hh⟩
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hu
  refine le_trans ?_ (outbound_live C L _ hr)
  rw [outbound_at C L (L.removal_parent i hi),targetAt_eq Z i hi]
  exact (Z.incoming_bounds i U).2.trans
    ((max_le (H.outgoing_nn i U) (H.assigned_le i hi)).trans (H.outgoing_paid E i U))

include E in
theorem root_net_le (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    clearedNet C L Z.liveTarget U ≤
      Z.rootAdd i U - (gamma:ℝ)*(H.outgoing i U + Z.incoming i U / 2) := by
  by_cases hr : Fin.last n ∈ U
  · obtain ⟨_,_,_,hn,_,_,hcap,_⟩ := H.eligible E i hu
    simp only [clearedNet,hr,↓reduceIte,liveTarget,rootAdd,HeadSite.surcharge,lt_self_iff_false,
      mul_zero,add_zero]
    have h : H.outgoing i U + Z.incoming i U / 2 ≤ 4 := by linarith only [hn,hcap]
    linarith only [mul_le_mul_of_nonneg_left h gamma_nn]
  have h := H.net_le E i hu
  simpa only [clearedNet,liveTarget,rootAdd,siteNet,HeadT1.rootOrRestore,hr,↓reduceIte] using h

include E in
theorem root_sites_sum (hc : IsMetric c) :
    (∑ U ∈ members c ∩ L.removals,
      arrival hc d.u U * clearedNet C L Z.liveTarget U) ≤ atSites L Z.rootNet := by
  rw [L.sum_removed hc]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (d.positive (L.site i).level).le
  have h₁ := H.root_net_le E i (U := L.U i) (mem_insert_self _ _)
  have h₂ := H.root_net_le E i (U := L.V i) (mem_insert_of_mem (mem_singleton_self _))
  rw [rootNet,H.ordinary_funded i]
  linarith only [h₁,h₂]

end Selection
end Reservations.Assembly.SiteRequests

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
open Laminar.HeadSite
set_option maxHeartbeats 4100000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx

theorem root_assigned {Z : SiteRequests 𝕃} (H : Z.Selection) (E : H.plan.Placed C) (β : ℝ) :
    rootBalance hc hx C ht β ≤ survivingBalance hc hx C ht β + atSites 𝕃 Z.rootNet :=
  (root_surviving hc hx C ht (H.liveValid E) β).trans
    (add_le_add le_rfl (H.root_sites_sum E hc))

end Reservations.Review.Initial
#print axioms Reservations.Review.Initial.root_assigned

end
