import Reservations.SitePairCorrection
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Large assignment counts at the lower high rates (§12, pair:count)

The count, total increment and prior incidence are taken on precisely
the same set of positive large assignments. Each such assignment
contains at least 1−z minus its own prior incidence in the large link.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Incidence Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V v : Piece n}

def largeAssigned (s : Step n) (V : Piece n) :=
  (q.highPositive s).filter fun v => 0 < q.largeRise s V v

def largePrior (s : Step n) (V : Piece n) :=
  ∑ v ∈ q.largeAssigned s V, q.time v s.live

theorem large_mem (hv : v ∈ q.largeAssigned s V) :
    v ∈ q.contributes ∧ 0 < q.rise thresholdQ v s ∧ 0 < q.largeRise s V v := by
  obtain ⟨hv,hr⟩ := mem_filter.mp hv
  exact ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2,hr⟩

theorem large_time_nn (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hv : v ∈ q.largeAssigned s V) : 0 ≤ q.time v s.live :=
  q.time_nn hx (mem_filter.mp (q.large_mem hv).1).1 hs

theorem large_sum (hx : x ∈ subtourLP n) (s : Step n) (V : Piece n) :
    q.largeTotal s V = ∑ v ∈ q.largeAssigned s V, q.largeRise s V v := by
  refine (sum_subset (filter_subset _ _) (fun v hv hn => ?_)).symm
  exact le_antisymm (not_lt.mp (fun h => hn (mem_filter.mpr ⟨hv,h⟩))) (q.high_split_nn hx s V v).1

theorem large_counted (hx : x ∈ subtourLP n) (h : HighPair x s U V)
    (hz : (s.trial x).z < 1-thresholdQ) (hv : v ∈ q.largeAssigned s V) :
    1-(s.trial x).z ≤ q.time v s.live + R.link V v ∧
      q.largeRise s V v + q.time v s.live ≤ oddsQ*(s.trial x).z := by
  obtain ⟨_,hr,hp⟩ := q.large_mem hv
  have hb : 1-(s.trial x).z ≤ q.time v s.live + R.link V v := by
    by_contra hn
    rw [largeRise,ite_eq_left hz,ite_eq_right hn] at hp
    exact lt_irrefl _ hp
  rw [largeRise,ite_eq_left hz,ite_eq_left hb]
  have hz0 := paperPolicy.nonneg.trans (paperPolicy.ordered.trans (paperPolicy.ordered'.trans h.high))
  exact ⟨hb,le_sub_iff_add_le.mp (increase_bound paperPolicy.theta_nn paperPolicy.theta_lt
    (R.load_nn hx s v) hr hz0 hz hb (link_to_end hx v h.right)).1⟩

theorem count_prior (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (h : HighPair x s U V) (hz : (s.trial x).z < 1-thresholdQ) :
    0 ≤ q.largePrior s V ∧
    q.largeTotal s V + q.largePrior s V ≤
      ((q.largeAssigned s V).card:ℝ)*(oddsQ*(s.trial x).z) ∧
    ((q.largeAssigned s V).card:ℝ)*(1-(s.trial x).z) -
      (q.highCapacity s + (cutSum x V-2)) ≤ q.largePrior s V := by
  refine ⟨sum_nonneg (fun _ hv => q.large_time_nn hx hs hv),?_,?_⟩
  · rw [q.large_sum hx,largePrior,← sum_add_distrib,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hv => (q.large_counted hx h hz hv).2
  have hc : (∑ v ∈ q.largeAssigned s V, R.link V v) ≤ q.highCapacity s + (cutSum x V-2) :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => R.link_nn hx _ _)).trans
      (q.high_capacity hx hs h.right)
  have hh : (∑ _v ∈ q.largeAssigned s V, (1-(s.trial x).z)) ≤
      ∑ v ∈ q.largeAssigned s V, (q.time v s.live + R.link V v) :=
    sum_le_sum fun _ hv => (q.large_counted hx h hz hv).1
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at hh
  rw [largePrior]
  linarith only [hc,hh]

theorem large_offer_count (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    {p : ℝ} (hp : q.LargeOffer s V p) (hn : (q.largeAssigned s V).card ≠ 0) :
    1-(s.trial x).z ≤ p + q.largePrior s V := by
  rcases hp with ⟨_,hem⟩|⟨v,hv,hr,he,_⟩
  · have hh := sum_pos (s := q.largeAssigned s V) (f := q.largeRise s V)
      (fun _ hv => (q.large_mem hv).2.2) (card_pos.mp (Nat.pos_of_ne_zero hn))
    rw [← q.large_sum hx,hem] at hh
    exact (lt_irrefl _ hh).elim
  have hh : q.time v s.live ≤ q.largePrior s V :=
    single_le_sum (f := fun w => q.time w s.live) (fun _ hw => q.large_time_nn hx hs hw)
      (show v ∈ q.largeAssigned s V from mem_filter.mpr ⟨hv,hr⟩)
  linarith only [hh,he]

end Reservations.Bands.Region.Schedule
