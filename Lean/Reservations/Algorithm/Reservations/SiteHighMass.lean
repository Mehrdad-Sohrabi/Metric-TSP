import Reservations.SiteHighSplit

/-! # The high-site assignment allowances on the two actual branches (§12)
The branch is determined from positive rises, not from the existence
of secondary components. Each endpoint is charged using its own rate.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Incidence Grid
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V v A : Piece n}

theorem kappa_before_jump : paperPolicy.κ₀ < 1-thresholdQ := by
  change (Column.k0:ℝ) < 1-(Column.theta:ℝ)
  exact_mod_cast (by decide +kernel : Column.k0 < 1-Column.theta)

theorem high_small (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (h : HighPair x s U V) (hv : v ∈ q.contributes) (hr : 0 < q.smallRise s V v) :
    q.smallRise s V v ≤ oddsQ*paperPolicy.κ₀-q.effectivePrior s V v ∧
    oddsQ*paperPolicy.κ₀-q.effectivePrior s V v ≤
      alpha thresholdQ paperPolicy.κ₀ * R.link U v -
        (1-alpha thresholdQ paperPolicy.κ₀)*q.effectivePrior s V v := by
  obtain ⟨_,hc,hb⟩ := q.high_small_contact hx hq hs h hv hr
  have hn := paperPolicy.theta_nn
  have hl := paperPolicy.theta_lt
  have h0 := (q.high_split_nn hx s V v).1
  have hh := (remainder_rise hn hl (R.load_nn hx s v) h0 (sub_pos.mp hr)).2
  change increase thresholdQ (q.effectivePrior s V v) (R.load s v - q.largeRise s V v) =
    q.smallRise s V v at hh
  have hu : R.link U v ≤ R.load s v - q.largeRise s V v := by
    rw [h.split R (q.selected s hs) v]
    linarith only [hb]
  have hm := (R.link_nn hx U v).trans hu
  have hr' := hr.trans_eq hh.symm
  rw [← hh]
  exact increase_bound hn hl hm hr' (paperPolicy.nonneg.trans paperPolicy.ordered)
    kappa_before_jump hc hu

theorem prior_nonneg (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (hv : v ∈ q.contributes)
    (V : Piece n) : 0 ≤ q.effectivePrior s V v :=
  add_nonneg (q.time_nn hx (mem_filter.mp hv).1 hs) (q.high_split_nn hx s V v).1

theorem high_small_link (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (h : HighPair x s U V) (hv : v ∈ q.contributes) :
    q.smallRise s V v ≤ alpha thresholdQ paperPolicy.κ₀ * R.link U v := by
  have htop : paperPolicy.κ₀ ≤ 1 := by linarith only [kappa_before_jump,paperPolicy.theta_nn]
  obtain ⟨h0,h1⟩ := alpha_interval paperPolicy.theta_nn paperPolicy.theta_lt
    (paperPolicy.nonneg.trans paperPolicy.ordered) htop
  rcases le_or_gt (q.smallRise s V v) 0 with hr|hr
  · exact hr.trans (mul_nonneg h0 (R.link_nn hx _ _))
  have ht := q.prior_nonneg hx hs hv V
  obtain ⟨ha,hb⟩ := q.high_small hx hq hs h hv hr
  exact (ha.trans hb).trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr h1) ht))

def highPositive (s : Step n) := q.contributes.filter fun v => 0 < q.rise thresholdQ v s
def branchTwo (s : Step n) : Bool := decide (¬ q.highPositive s ⊆ s.C)
def highCapacity (s : Step n) :=
  1+(s.trial x).z + if q.branchTwo s then thresholdQ else 0

theorem branch_strong (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hb : q.branchTwo s = true) : q.sideCredit s = 1 := by
  obtain ⟨v,hv,hn⟩ := not_subset.mp (of_decide_eq_true hb : ¬ q.highPositive s ⊆ s.C)
  obtain ⟨hv,hr⟩ := mem_filter.mp hv
  exact q.secondary_forces_unit hx hq hs hv hn hr

theorem high_capacity (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (ha : A ∈ s.ends) :
    (∑ v ∈ q.highPositive s, R.link A v) ≤ q.highCapacity s + (cutSum x A-2) := by
  rw [highCapacity,branchTwo]
  by_cases hp : q.highPositive s ⊆ s.C
  · rw [ite_eq_right (by simpa using hp : ¬decide (¬q.highPositive s ⊆ s.C) = true)]
    have hh := sum_le_sum_of_subset_of_nonneg (f := R.link A) hp (fun _ _ _ => R.link_nn hx _ _)
    have he : (s.trial x).z = 1 - pairSum x s.U s.V - (s.trial x).b := rfl
    linarith only [hh,he,q.principal_links hx hs ha,(q.selected s hs).dual ha]
  rw [ite_eq_left (decide_eq_true hp)]
  have hle : q.sideRoom s ≤ thresholdQ := by
    rw [sideRoom]
    split
    · exact paperPolicy.theta_nn
    exact le_rfl
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => R.link_nn hx _ _)).trans ((q.member_capacity hx hs ha).trans ?_)
  linarith only [hle]

def smallTotal (s : Step n) (V : Piece n) := ∑ v ∈ q.highPositive s, q.smallRise s V v
def largeTotal (s : Step n) (V : Piece n) := ∑ v ∈ q.highPositive s, q.largeRise s V v

theorem high_split_total (s : Step n) (V : Piece n) :
    q.smallTotal s V + q.largeTotal s V =
      ∑ B ∈ q.contributes, q.rise thresholdQ B s := by
  rw [smallTotal,largeTotal,← sum_add_distrib]
  simp only [smallRise,sub_add_cancel]
  refine sum_subset (filter_subset _ _) fun B hb hn => ?_
  exact le_antisymm (not_lt.mp fun hr => hn (mem_filter.mpr ⟨hb,hr⟩)) (le_max_left _ _)

theorem high_amounts (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (h : HighPair x s U V) :
    q.smallTotal s V ≤ alpha thresholdQ paperPolicy.κ₀ * (q.highCapacity s + (cutSum x U-2)) ∧
    q.largeTotal s V ≤ alpha thresholdQ (s.trial x).z * (q.highCapacity s + (cutSum x V-2)) := by
  have hn := paperPolicy.theta_nn
  have hl := paperPolicy.theta_lt
  have hz0 := paperPolicy.nonneg.trans (paperPolicy.ordered.trans (paperPolicy.ordered'.trans h.high))
  have htop := paperPolicy.ordered'.trans (h.high.trans h.top)
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.high_capacity hx hs h.left)
      (alpha_interval hn hl (paperPolicy.nonneg.trans paperPolicy.ordered) htop).1)
    rw [mul_sum]
    exact sum_le_sum fun _ hv => q.high_small_link hx hq hs h (mem_filter.mp hv).1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.high_capacity hx hs h.right)
      (alpha_interval hn hl hz0 h.top).1)
    rw [mul_sum]
    exact sum_le_sum fun _ hv => q.high_large hx hs h (mem_filter.mp hv).1

end Reservations.Bands.Region.Schedule
