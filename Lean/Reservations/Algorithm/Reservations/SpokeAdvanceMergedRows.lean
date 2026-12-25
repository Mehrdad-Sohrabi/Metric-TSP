import Reservations.SpokeAdvanceMergedPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Automatic removal of the most expensive eligible residuals at the
0.025 split. Eight independent rows fit the revised offer multiplier. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Bands.Region.Schedule Bypass
set_option maxHeartbeats 460000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {A B U V : Piece (n+1)} {t : ℝ} {e : Label (n+1)}
namespace Bypass

def quickSet (W : Realized L T) (pay : Fin L.m → ℝ) :=
  univ.filter fun i => 0 < pay i ∧ Charge W pay i ∧ ∃ K, Route.Ready L i 0.025 K

def quickRows (W : Realized L T) (pay : Fin L.m → ℝ) (b : ℕ) :=
  Route.topRows L (quickSet W pay) (Route.bin L 0.025) pay b

theorem quick_bound (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (pay : Fin L.m → ℝ) (b : ℕ) :
    (∑ i ∈ quickRows W pay b, max 0 (pay i)) ≤ b * 2.51 * offerGain W := by
  let F := Route.bin L 0.025
  let S := quickSet W pay
  let R := Route.rows L S F pay
  have ready : ∀ i ∈ S, Route.Ready L i 0.025 (F i) :=
    fun _ hi => Route.at_bin (mem_filter.mp hi).2.2.2
  have each (k : ℕ) : (∑ i ∈ R k, max 0 (pay i)) ≤ 2.51 * offerGain W := by
    have h : Route.Compatible L (R k) 0.025 F := Route.row_compatible ready k
    have sub : R k ⊆ S := filter_subset _ _
    have eq : (∑ i ∈ R k, max 0 (pay i)) = ∑ i ∈ R k, pay i :=
      sum_congr rfl (fun _ hi => max_eq_right (mem_filter.mp (sub hi)).2.1.le)
    rw [eq]
    exact compatible hc hT full h fun _ hi => (mem_filter.mp (sub hi)).2.2.1
  rw [quickRows,Route.top_eq]
  change (∑ i ∈ (range b).biUnion R, max 0 (pay i)) ≤ _
  induction b with
  | zero => simp
  | succ b ih =>
    rw [range_add_one,biUnion_insert]
    have nn : 0 ≤ ∑ i ∈ (R b ∩ (range b).biUnion R), max 0 (pay i) :=
      sum_nonneg fun _ _ => le_max_left .. 
    exact (le_add_of_nonneg_right nn).trans
      (sum_union_inter.le.trans ((add_le_add (each b) ih).trans_eq (by push_cast; ring)))

theorem eight_rows (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (pay : Fin L.m → ℝ) :
    (∑ i ∈ quickRows W pay 8, max 0 (pay i)) ≤ 20.08 * offerGain W := by
  have h := quick_bound W hc hT full pay 8
  norm_num at h ⊢
  exact h

theorem automatic_ready (hi : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i (L.U i) (anchorMass L i))
    (Y : L.Anchor i (L.V i) (anchorMass L i))
    (split : Early.Split L i) (plain : Route.Plain L i)
    (top : part L (Route.top L i) X.A = part L (Route.top L i) Y.A)
    (stay : Own L i (Early.base L i) (L.U i) X.A) :
    ∃ K, Route.Ready L i 0.025 K :=
  ⟨_,plain,X,Y,rfl,top.symm,anchors_separate X Y hi full split,stay⟩

variable {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
    {l w z : Fin L.m → ℝ} {rx : RationalData x} {far pay : Fin L.m → ℝ}
    {C : ChildTrees d}
local notation "𝒵" => fundedRequests L p q z l w

theorem actual_entry (H : (𝒵).Selection) (E : H.plan.Placed C)
    (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (ha : FarDirections L far) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) (ht : HighDirections L z) (hw : WitnessDirections L w)
    (hi : farClass L i) (high : 0.05 ≤ W.pairPrice i)
    (small : W.balance i < L.price i * 0.00319)
    (pos : 0 < pay i)
    (bound : pay i + 18.55 * Early.funds L i ≤
      Discount.rest rx W (revisedPrice rx H E far (fundedSupplement L rx)) i +
        L.price i * siteReserve L i - 14.55 * shareAt W i)
    (ready : ∃ K, Route.Ready L i 0.025 K) :
    i ∈ quickSet W pay := by
  refine mem_filter.mpr ⟨mem_univ _,pos,⟨hi,high,small,?_⟩,ready⟩
  have low := bound.trans (actual_far_price H E W hc hT ha full hq ht hw hi)
  rw [shareAt] at low
  linarith only [low,Early.funds_nn L i,W.unspent_nonneg i,funds_nonneg W hc hT i,
    mul_nonneg (sitePrice_nonneg L i) (fixedSurplus_nn W i)]

end Bypass
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Bypass.eight_rows
#print axioms Reservations.Assembly.Discount.Cutoff.Bypass.actual_entry
