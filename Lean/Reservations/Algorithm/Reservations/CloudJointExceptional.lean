import Reservations.CloudJointTriangles
import Reservations.CloudJointFocused
import Reservations.CloudJointComponents
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A separate charge for exceptional rows from each region. This
retains the ordinary signed returns on every untouched component.
All the remaining fragmented rows have a single top component on
at least one side, or a single final component on that side. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly Discount.Cutoff Bands.Residual Triangle
set_option maxHeartbeats 1600000
set_option maxRecDepth 10800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ} {i : Fin L.m} {R : d.Region}
  {A : Finset (Fin L.m)}

def exception (L : d.Schedules hx) (i : Fin L.m) :=
  Exceptional L i (finalKey L (L.site i))

def central (L : d.Schedules hx) (pay : Fin L.m → ℝ) :=
  (fragmented L pay univ).filter (fun i => ¬exception L i)

def exceptional (L : d.Schedules hx) (pay : Fin L.m → ℝ) (R : d.Region) :=
  ((fragmented L pay univ).filter (exception L)).filter fun i => L.site i = R

def used (L : d.Schedules hx) (pay : Fin L.m → ℝ) (R : d.Region) :=
  if (exceptional L pay R).Nonempty then 0.062563 * R.price else 0

theorem exceptional_price (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay) (R : d.Region) :
    (∑ i ∈ exceptional L pay R, pay i) + used L pay R ≤
      ∑ s ∈ (L.localPlan R).steps, 0.062563 * R.price * (s.increase R:ℝ) := by
  let B := exceptional L pay R
  have reg (i) (hi : i ∈ B) : L.site i = R := (mem_filter.mp hi).2
  have pos (i) (hi : i ∈ B) : 0 < pay i :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).1).2.1
  have repr (i) (hi : i ∈ B) : Exceptional L i (finalKey L R) := by
    rw [← reg i hi]
    exact (mem_filter.mp (mem_filter.mp hi).1).2
  have nn : 0 ≤ 0.062563 * R.price := mul_nonneg (by norm_num) (d.positive _).le
  rw [used]
  rcases B.eq_empty_or_nonempty with emp|ne
  · change exceptional L pay R = ∅ at emp
    rw [ite_eq_right (not_nonempty_iff_eq_empty.mpr emp),emp,sum_empty,add_zero]
    exact sum_nonneg fun _ _ => mul_nonneg nn (Nat.cast_nonneg _)
  rw [ite_eq_left ne,← mul_sum]
  have count : (B.card:ℝ) + 2 ≤ ((L.localPlan R).pieces.card:ℝ) := by
    exact_mod_cast final_count full reg (fun i hi => (P.pending i (pos i hi)).2.2.1) repr ne
  rw [(L.localPlan R).piece_count] at count
  have h : (∑ i ∈ B, pay i) ≤ ∑ _i ∈ B, 0.062563 * R.price := by
    refine sum_le_sum fun i hi => ?_
    rw [← reg i hi]
    exact Marker.upper_bound hc hT (P.tight _ (pos i hi)).1
  rw [sum_const,nsmul_eq_mul] at h
  change (∑ i ∈ B, pay i) + 0.062563 * R.price ≤ _
  linarith only [h,mul_le_mul_of_nonneg_left count nn]

theorem separates (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay) :
    (∑ i ∈ fragmented L pay univ, pay i) + (∑ R, used L pay R) ≤
      (∑ i ∈ central L pay, pay i) +
        ∑ i, 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) := by
  have payR := sum_le_sum (s:=univ) fun R _ => exceptional_price hc hT full P R
  rw [sum_add_distrib,← L.by_region (fun R s => 0.062563 * R.price * (s.increase R:ℝ))] at payR
  have eq : (∑ R, ∑ i ∈ exceptional L pay R, pay i) =
      ∑ i ∈ (fragmented L pay univ).filter (exception L), pay i :=
    sum_fiberwise_of_maps_to (g:=L.site) (fun _ _ => mem_univ _) _
  rw [eq] at payR
  rw [central,← sum_filter_add_sum_filter_not (fragmented L pay univ) (exception L) pay,
    add_comm (∑ i ∈ (fragmented L pay univ).filter (exception L), pay i),add_assoc]
  exact add_le_add le_rfl payR

/-- At a remaining row, every final contact belongs to an anchor's
final component. A distinct early piece must split off inside one
of these two components. -/
theorem internal_split (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay)
    (hi : i ∈ central L pay) (X : L.Anchor i (L.U i) (anchorMass L i))
    (Y : L.Anchor i (L.V i) (anchorMass L i)) :
    ∃ Z ∈ contacts L i,
      part L (Early.base L i) Z ≠ part L (Early.base L i) X.A ∧
      part L (Early.base L i) Z ≠ part L (Early.base L i) Y.A ∧
      (finalKey L (L.site i) X.A = finalKey L (L.site i) Z ∨
        finalKey L (L.site i) Y.A = finalKey L (L.site i) Z) := by
  obtain ⟨h,no⟩ := mem_filter.mp hi
  obtain ⟨Z,hz,nx,ny⟩ := (obstruction hc hT full P h X Y).2
  refine ⟨Z,hz,nx,ny,or_iff_not_imp_left.mpr ?_⟩
  exact fun a => by_contra (fun b => no ⟨X,Y,Z,hz,a,b⟩)

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.exceptional_price
#print axioms Reservations.Manuscript.Sparse.Shore.separates
#print axioms Reservations.Manuscript.Sparse.Shore.internal_split
