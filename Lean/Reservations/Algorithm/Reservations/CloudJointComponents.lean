import Reservations.CloudJointGeometry
import Reservations.PairPositive
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Compare all remaining sites, including nested sites, to the number
of early components represented in their region. Each additional final
component has a corresponding removal fee. -/
noncomputable section
namespace Reservations.Manuscript.Sparse
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Finset Classical Grid Bands.Schedules
open Discount.Cutoff Spokes Matching Route Bands.Residual
open Early.Concentration
set_option maxHeartbeats 1600000
set_option maxRecDepth 10800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ} {i : Fin L.m} {R : d.Region}

def inRegion (L : d.Schedules hx) (pay : Fin L.m → ℝ) (R : d.Region) :=
  (residual L pay univ).filter (fun i => L.site i = R)

def terminals (L : d.Schedules hx) (pay : Fin L.m → ℝ) (R : d.Region) :=
  (inRegion L pay R).biUnion (group L)

def missingFee (L : d.Schedules hx) (pay : Fin L.m → ℝ) (i : Fin L.m) :=
  0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) - max 0 (boost L i - pay i)

def excessPieces (L : d.Schedules hx) (pay : Fin L.m → ℝ) (R : d.Region) :=
  0.062563 * R.price *
    ((max 1 (terminals L pay R).card:ℕ) - ((L.localPlan R).pieces.card:ℝ))

def componentBill (L : d.Schedules hx) (pay : Fin L.m → ℝ) :=
  (∑ R, excessPieces L pay R) + ∑ i, missingFee L pay i

theorem enough_terminals (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (P : Prices W pay) (R : d.Region) :
    (inRegion L pay R).card + 1 ≤ max 1 (terminals L pay R).card := by
  rcases (inRegion L pay R).eq_empty_or_nonempty with e|ne
  · rw [e,card_empty,zero_add]
    exact le_max_left ..
  have sub : inRegion L pay R ⊆ row L R.level := by
    intro i hi
    exact in_row.mpr (congrArg Bands.Region.level (mem_filter.mp hi).2)
  refine le_trans (strict_hall sub ne ?_) (le_max_right ..)
  intro i hi
  have pos := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
  exact (show (2:ℝ) < 2.01 by norm_num).trans (available hc hT P pos)

theorem region_bound (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (P : Prices W pay) (R : d.Region) :
    (∑ i ∈ inRegion L pay R, (pay i - boost L i)) ≤ excessPieces L pay R +
      ∑ s ∈ (L.localPlan R).steps, 0.062563 * R.price * (s.increase R:ℝ) := by
  have h (i) (hi : i ∈ inRegion L pay R) :
      pay i - boost L i ≤ 0.062563 * R.price := by
    obtain ⟨hr,eq⟩ := mem_filter.mp hi
    have pos := (boost_nn L i).trans_lt (mem_filter.mp (mem_filter.mp hr).1).2
    rw [← eq]
    exact (sub_le_self _ (boost_nn L i)).trans (Marker.upper_bound hc hT (P.tight _ pos).1)
  have rows := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at rows
  have count : ((inRegion L pay R).card:ℝ) + 1 ≤ (max 1 (terminals L pay R).card:ℕ) := by
    exact_mod_cast enough_terminals hc hT P R
  have price : 0 ≤ 0.062563 * R.price := mul_nonneg (by norm_num) (d.positive _).le
  rw [excessPieces,← mul_sum,(L.localPlan R).piece_count]
  linarith only [rows,mul_le_mul_of_nonneg_left count price]

theorem component_bound (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (P : Prices W pay) :
    (∑ i ∈ residual L pay univ, (pay i - boost L i)) -
      (∑ i, max 0 (boost L i - pay i)) ≤ componentBill L pay := by
  have h := sum_le_sum (s:=univ) fun R _ => region_bound hc hT P R
  rw [sum_add_distrib,← L.by_region (fun R s => 0.062563 * R.price * (s.increase R:ℝ))] at h
  have eq : (∑ R, ∑ i ∈ inRegion L pay R, (pay i - boost L i)) =
      ∑ i ∈ residual L pay univ, (pay i - boost L i) :=
    sum_fiberwise_of_maps_to (g:=L.site) (fun _ _ => mem_univ _) _
  rw [eq,sum_sub_distrib] at h
  simp only [componentBill,missingFee,sum_sub_distrib,← add_sub_assoc]
  exact sub_le_sub h le_rfl

theorem fee_of_primary (hp : L.Principal i) : missingFee L pay i ≤ 0 := by
  change (L.step i).increase (L.site i) = 0 at hp
  rw [missingFee,hp,Nat.cast_zero,mul_zero]
  exact sub_nonpos.mpr (le_max_left ..)

variable {rx : RationalData x} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {far : Fin L.m → ℝ}
  {H : (fundedRequests L p q t l w).Selection}

open Discount
theorem fee_of_assigned (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (covered : ∀ i, pay i + 18.55 * Early.funds L i + sideReceipt L i ≤ netBill rx H far W i)
    (hi : lowPairUsed L i ∨ singleAssigned L i) :
    missingFee L pay i ≤ 0 := by
  by_cases primary : L.Principal i
  · exact fee_of_primary primary
  have cost : netBill rx H far W i ≤ -(L.price i * componentFees L i) := by
    rw [netBill,finalBill]
    have share := share_nn hc hT W i
    by_cases low : lowPairUsed L i
    · have notFar : ¬farClass L i := fun h => primary (direct_off L h.1.2.1).1
      rw [ite_eq_left low,farDue,ite_eq_right notFar]
      linarith only [share,mul_le_mul_of_nonneg_left
        (min_le_left (0:ℝ) (connectorDue L i)) (sitePrice_nonneg L i),
        funds_nonneg W hc hT i,mul_nonneg (sitePrice_nonneg L i) (fixedSurplus_nn W i)]
    have single := hi.resolve_left low
    rw [ite_eq_right low,caseBill,ite_eq_left single.1,ite_eq_right low,ite_eq_left single]
    linarith only [share,spendable_nn W hc hT i]
  rw [missingFee]
  apply sub_nonpos.mpr
  refine le_trans ?_ (le_max_right ..)
  rw [componentFees] at cost
  have nn := mul_nonneg (sitePrice_nonneg L i) (Nat.cast_nonneg
    (α:=ℝ) ((L.step i).increase (L.site i)))
  linarith only [nn,covered i,cost,Early.funds_nn L i,side_receipt_nn L i,boost_nn L i]

theorem unpaid_fee (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (covered : ∀ i, pay i + 18.55 * Early.funds L i + sideReceipt L i ≤ netBill rx H far W i)
    (pos : 0 < missingFee L pay i) :
    0 < (L.step i).increase (L.site i) ∧
      ((Column.k0:ℝ) ≤ (L.trial i).z ∨ lowOpen L i) := by
  have secondary : ¬ L.Principal i := fun h => pos.not_ge (fee_of_primary h)
  refine ⟨Nat.pos_of_ne_zero secondary,?_⟩
  rcases le_or_gt (Column.k0:ℝ) (L.trial i).z with hz|hz
  · exact .inl hz
  right
  refine ⟨hz,?_⟩
  by_contra closed
  have a : smallAssigned L i = true := Bool.eq_true_of_not_eq_false (fun h => closed (.inl h))
  have b : largeAssigned L i = true := Bool.eq_true_of_not_eq_false (fun h => closed (.inr h))
  apply pos.not_ge (fee_of_assigned hc hT covered ?_)
  rcases le_or_gt (largeEx L i) (Column.y:ℝ) with hy|hy
  · exact .inl ⟨hz,hy,a,b⟩
  exact .inr ⟨hz,hy,a,b⟩

end Reservations.Manuscript.Sparse
#print axioms Reservations.Manuscript.Sparse.component_bound
#print axioms Reservations.Manuscript.Sparse.unpaid_fee
