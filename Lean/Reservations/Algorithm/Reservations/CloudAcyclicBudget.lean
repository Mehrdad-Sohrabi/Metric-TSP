import Reservations.CloudAcyclicRates
import Reservations.CloudJointOffer
import Reservations.CloudJointMarker
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exclusive-path payment in regions with lower removals

The portfolio uses the supplied trace at each site. A site whose
right anchor does not contain the other right contacts is eligible
for the oriented selection, even with a lower-level removal in its
region. Discarded rows use only the extra unit at exclusive paths. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker.Lifted
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
open Matching hiding Scene chamber at_chamber
open Spokes.PieceBudget RecursiveTSP.Price.Exposure
variable {E F : Labels (n+1)} {Z : Piece (n+1)}



open Reservations.Manuscript.Sparse
variable {pay : Fin L.m → ℝ}

theorem portfolio_outside (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (obs : ∀ i ∈ S, Trace L i h)
    (off : ∀ i, ∀ hi : i ∈ S, ¬ Own L i (splitAt L i h) (L.V i) (obs i hi).Y.A) :
    ∃ path, ∃ R : Portfolio W S h path, R.Outside := by
  choose! path ok using fun i (hi : i ∈ S) => (obs i hi).extract W hT
  exact ⟨path,⟨obs,fun i hi => (ok i hi).1,fun i hi => (ok i hi).2⟩,off⟩

theorem scaled (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (pr : ∀ i ∈ S, Mate.Tight W pay i) (obs : ∀ i ∈ S, Trace L i 0.025)
    (off : ∀ i, ∀ hi : i ∈ S, ¬ Own L i (splitAt L i 0.025) (L.V i) (obs i hi).Y.A)
    (s b : ℝ) (pos : 0 ≤ b) (left : 8.94 ≤ b*(s+0.0491)) (right : 2.68 ≤ b*(s+0.0044))
    (low : ∀ i ∈ S, s * L.price i ≤ pay i) :
    (∑ i ∈ S, L.price i) ≤ b * tourRoom W := by
  obtain ⟨path,R,outside⟩ := portfolio_outside W hT obs off
  obtain ⟨A,e,P,size,fit⟩ := R.oriented_pick hT full outside
  obtain ⟨F,_,avoid,gain⟩ := P.limited hT full fit hn hc unit
  let Q := P.selection
  have eq : (∑ i ∈ A, (units path S i:ℝ) * L.price i) =
      ∑ j, (units path S (Q.pick j):ℝ) * L.price (Q.pick j) := by
    change (∑ i ∈ Q.sites, (units path S i:ℝ) * L.price i) = _
    conv_lhs => rw [← Q.image]
    exact sum_image Q.reverse.injective.injOn
  refine size.trans (le_trans ?_ (mul_le_mul_of_nonneg_left gain pos))
  rw [eq,mul_sum]
  refine sum_le_sum fun j _ => ?_
  let i := Q.pick j
  have hs : i ∈ S := P.subset (Q.mem j)
  have rate : (units path S i:ℝ) ≤ 2 := by
    unfold units
    split <;> norm_num
  by_cases yes : i ∈ F
  · have ne : ¬ Exclusive path S i := fun solo => avoid j solo yes
    have single : (units path S i:ℝ) = 1 := by simp [units,ne]
    exact Rate.scale (u:=(units path S i:ℝ)) pos
      (show (units path S i:ℝ) * 2.68 ≤ b*(s+0.0044) by rwa [single,one_mul])
      (by norm_num) (sitePrice_nonneg L i) (low i hs) (P.reversed full hT pr hc F j yes)
  exact Rate.scale (u:=(units path S i:ℝ)) pos
    (show (units path S i:ℝ) * 4.47 ≤ b*(s+0.0491) by linarith only [rate,left])
    (by norm_num) (sitePrice_nonneg L i) (low i hs) (P.direct full hT pr hc F j yes)

theorem exclusive_budget (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (pr : ∀ i ∈ S, Mate.Tight W pay i) (obs : ∀ i ∈ S, Trace L i 0.025)
    (off : ∀ i, ∀ hi : i ∈ S, ¬ Own L i (splitAt L i 0.025) (L.V i) (obs i hi).Y.A) (pos : ∀ i ∈ S, 0 ≤ pay i) :
    (∑ i ∈ S, pay i) ≤ 5.70 * tourRoom W := by
  obtain ⟨path,R,outside⟩ := portfolio_outside W hT obs off
  obtain ⟨A,e,P,size,fit⟩ := R.oriented_pick hT full outside
  obtain ⟨F,_,avoid,gain⟩ := P.limited hT full fit hn hc unit
  let Q := P.selection
  let quote := fun i => pay i + 0.062563 * (((units path S i:ℝ) - 1) * L.price i)
  have keep : (∑ i ∈ S, pay i) ≤ ∑ i ∈ A, quote i :=
    replace_discarded pay L.price (units path S) P.subset
      (fun i hi => upper_bound hc hT (pr i hi).1) size
  have eq : (∑ i ∈ A, quote i) = ∑ j, quote (Q.pick j) := by
    change (∑ i ∈ Q.sites, quote i) = _
    conv_lhs => rw [← Q.image]
    exact sum_image Q.reverse.injective.injOn
  refine keep.trans (le_trans ?_ (mul_le_mul_of_nonneg_left gain (by norm_num)))
  rw [eq,mul_sum]
  refine sum_le_sum fun j _ => ?_
  let i := Q.pick j
  have hs : i ∈ S := P.subset (Q.mem j)
  have nn := sitePrice_nonneg L i
  by_cases yes : i ∈ F
  · have no : ¬ Exclusive path S i := fun solo => avoid j solo yes
    have one : (units path S i:ℝ) = 1 := by simp [units,no]
    change quote i ≤ _
    rw [show quote i = pay i by simp only [quote,one,sub_self,zero_mul,mul_zero,add_zero]]
    exact next_charge (pos i hs) nn (P.reversed full hT pr hc F j yes)
  have rate : (units path S i:ℝ) ≤ 2 := by
    unfold units
    split <;> norm_num
  have h : ((units path S i:ℝ) - 1) * L.price i ≤ L.price i :=
    mul_le_of_le_one_left nn (by linarith only [rate])
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.062563))).trans
    (first_charge (pos i hs) nn (P.direct full hT pr hc F j yes))


end Reservations.Assembly.Discount.Cutoff.Marker.Lifted
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Lifted.scaled
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Lifted.exclusive_budget
