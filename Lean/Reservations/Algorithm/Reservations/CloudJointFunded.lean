import Reservations.CloudJointMatched
import Reservations.CloudJointDistant
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The separated rows in each region after accounting for the
actual increase credits. An assigned label is a physical tree edge,
but it may still require an exchange across the two final components. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
open Discount.Cutoff Spokes Triangle
set_option maxHeartbeats 2200000
set_option maxRecDepth 10800

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ} {i : Fin L.m} {R : d.Region}
  {rx : RationalData x} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {far : Fin L.m → ℝ}
  {H : (fundedRequests L p q t l w).Selection}

def rows (L : d.Schedules hx) (pay : Fin L.m → ℝ) (R : d.Region) :=
  (distant L pay univ).filter fun i => L.site i = R

theorem rows_pos (h : i ∈ rows L pay R) : 0 < pay i :=
  (mem_filter.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1).2.1

def reserve (L : d.Schedules hx) (pay : Fin L.m → ℝ) :=
  ∑ R, refund (L:=L) R (rows L pay R)

def LabelsAssigned (W : Realized L T) (pay : Fin L.m → ℝ)
    (A : d.Region → Finset (Fin L.m)) : Prop :=
  ∀ R, A R ⊆ rows L pay R ∧ HasLabels W (A R)

theorem assigned (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay) :
    ∃ A : d.Region → Finset (Fin L.m), LabelsAssigned W pay A ∧
      (∑ i ∈ distant L pay univ, pay i) + reserve L pay ≤
        (∑ R, ∑ i ∈ A R, pay i) +
        ∑ i, 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) := by
  have per (R : d.Region) :
      ∃ A ⊆ rows L pay R, HasLabels W A ∧
        (∑ i ∈ rows L pay R, pay i) + refund (L:=L) R (rows L pay R) ≤
          (∑ i ∈ A, pay i) + ∑ s ∈ (L.localPlan R).steps,
            0.062563 * R.price * (s.increase R:ℝ) := by
    have reg (i) (hi : i ∈ rows L pay R) : L.site i = R := (mem_filter.mp hi).2
    refine select_labels W hT full reg (fun i hi => (P.pending _ (rows_pos hi)).2.2.1)
      ?_ ?_ pay ?_
    · intro i hi
      obtain ⟨fragment,X,Y,_⟩ := mem_filter.mp (mem_filter.mp hi).1
      obtain ⟨Z,hz,nx,ny⟩ := (obstruction hc hT full P fragment X Y).2
      exact ⟨X,Y,Z,hz,nx.symm,ny.symm⟩
    · rintro ⟨i,hi⟩
      obtain ⟨X,Y,apart,_⟩ := (mem_filter.mp (mem_filter.mp hi).1).2
      rw [← reg i hi]
      exact two_final (mem_filter.mp X.final).2 (mem_filter.mp Y.final).2 apart
    · intro i hi
      rw [←reg i hi]
      exact Marker.upper_bound hc hT (P.tight i (rows_pos hi)).1
  choose A sub ok le using per
  refine ⟨A,fun R => ⟨sub R,ok R⟩,?_⟩
  have total := sum_le_sum (s:=univ) fun R _ => le R
  rw [sum_add_distrib,sum_add_distrib,
    ←L.by_region (fun R s => 0.062563 * R.price * (s.increase R:ℝ))] at total
  have eq : (∑ R, ∑ i ∈ rows L pay R, pay i) = ∑ i ∈ distant L pay univ, pay i :=
    sum_fiberwise_of_maps_to (g:=L.site) (fun _ _ => mem_univ _) _
  rw [eq] at total
  exact total

def FundedShortage (W : Realized L T) (hc : IsMetric c)
    (pay : Fin L.m → ℝ) (pole regional : ℝ) : Prop :=
  ∃ A : d.Region → Finset (Fin L.m), LabelsAssigned W pay A ∧
    pole + postSpokeRoom W hc + 16.15*tourRoom W +
      firstReturns hc d (HeadSite.childReturn L) + (poleCost:ℝ)*precision +
      reserve L pay <
    (∑ R, ∑ i ∈ A R, pay i) + regional

theorem funded (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay)
    {extra pole regional : ℝ} {fee : Fin L.m → ℝ}
    (paid : (∑ i, fee i) ≤ extra)
    (increase : ∀ i, 0.062563 * L.price i * ((L.step i).increase (L.site i):ℝ) ≤
      max 0 (-pay i) + fee i)
    (bad : DistantShortage W hc rx full H far (extra + pole) pay regional) :
    FundedShortage W hc pay pole regional := by
  obtain ⟨A,ok,le⟩ := assigned hc hT full P
  refine ⟨A,ok,?_⟩
  have fees := sum_le_sum (s:=univ) fun i _ => increase i
  rw [sum_add_distrib] at fees
  linarith only [fees,paid,le,distant_uncovered bad]

end Reservations.Manuscript.Sparse.Shore
