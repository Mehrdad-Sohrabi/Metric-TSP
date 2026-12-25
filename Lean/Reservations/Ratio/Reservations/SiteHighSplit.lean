import Reservations.SiteHighOverride

/-! # The split at incidence 1−θ for high sites (pair:inc)

Below the jump give the entire rise to an admissible contact. At and
above the jump give the large member its interval mass first. The
remainder is controlled at κ₀ using the actual increased prior.
-/
noncomputable section
namespace Reservations.Incidence
set_option maxHeartbeats 1100000

theorem peak_limit {θ a : ℝ} (hn : 0 ≤ θ) (hl : θ < 1) : tau θ a ≤ θ := by
  rcases le_total a θ with h|h
  · exact (tau_small hl h).trans_le h
  rw [tau_large hl h]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left h 1) (odds_nonneg hn hl)).trans_eq
    ((tau_large hl (le_refl θ)).symm.trans (tau_small hl (le_refl θ)))

theorem remainder_rise {θ t m p : ℝ} (hn : 0 ≤ θ) (hl : θ < 1) (hm : 0 ≤ m)
    (hp : 0 ≤ p) (hr : p < increase θ t m) :
    t+p < θ ∧ increase θ (t+p) (m-p) = increase θ t m - p := by
  have ht := positive_increase hn hl hm (hp.trans_lt hr)
  have hy : p < tau θ (t+m)-tau θ t := (lt_max_iff.mp hr).resolve_left hp.not_gt
  rw [tau_small hl ht.le] at hy
  have hl' : t+p < θ := by linarith only [hy,peak_limit hn hl (a := t+m)]
  refine ⟨hl',?_⟩
  rw [increase,increase,tau_small hl hl'.le,tau_small hl ht.le,
    show t+p+(m-p)=t+m by ring,max_eq_right (by linarith only [hy] : 0 ≤ tau θ (t+m)-(t+p)),
    max_eq_right (hp.trans hy.le)]
  ring

theorem alpha_interval {θ z : ℝ} (hn : 0 ≤ θ) (hl : θ < 1) (hz : 0 ≤ z) (hu : z ≤ 1) :
    0 ≤ alpha θ z ∧ alpha θ z ≤ 1 := by
  rw [alpha]
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨le_min zero_le_one (div_nonneg (mul_nonneg (odds_nonneg hn hl) hz)
    (sub_nonneg.mpr hu)),min_le_left _ _⟩

theorem alpha_above {θ z : ℝ} (hl : θ < 1) (hz : 1-θ ≤ z) (hu : z ≤ 1) :
    alpha θ z = 1 := by
  rw [alpha]
  split
  · rfl
  next he =>
    have h := hu.lt_of_ne he
    apply min_eq_left
    rw [le_div_iff₀ (sub_pos.mpr h),odds,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hl)]
    linarith only [hz]

end Reservations.Incidence

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Incidence Grid
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V v : Piece n}

structure HighPair (x : Vec n) (s : Step n) (U V : Piece n) : Prop where
  ends : s.ends = {U,V}
  ne : U ≠ V
  high : paperPolicy.fH ≤ (s.trial x).z
  top : (s.trial x).z ≤ 1
  large : paperPolicy.y < (s.trial x).large
  small : cutSum x U-2 ≤ paperPolicy.y

theorem HighPair.left (h : HighPair x s U V) : U ∈ s.ends := h.ends ▸ mem_insert_self ..
theorem HighPair.right (h : HighPair x s U V) : V ∈ s.ends :=
  h.ends ▸ mem_insert_of_mem (mem_singleton_self _)

theorem HighPair.split (h : HighPair x s U V) (R : Region d)
    (hs : s.Choice R) (v : Piece n) : R.load s v = R.link U v + R.link V v := by
  have hh := congrArg (fun S => ∑ A ∈ S, R.link A v) h.ends
  simp only [Step.ends,sum_pair hs.adj.ne,sum_pair h.ne] at hh
  exact hh

def largeRise (s : Step n) (V v : Piece n) :=
  if (s.trial x).z < 1-thresholdQ then
    if 1-(s.trial x).z ≤ q.time v s.live + R.link V v then q.rise thresholdQ v s else 0
  else min (q.rise thresholdQ v s) (R.link V v)

def smallRise (s : Step n) (V v : Piece n) := q.rise thresholdQ v s - q.largeRise s V v
def effectivePrior (s : Step n) (V v : Piece n) := q.time v s.live + q.largeRise s V v

theorem high_split_nn (hx : x ∈ subtourLP n) (s : Step n) (V v : Piece n) :
    0 ≤ q.largeRise s V v ∧ 0 ≤ q.smallRise s V v := by
  rw [smallRise,largeRise]
  have hr : 0 ≤ q.rise thresholdQ v s := le_max_left _ _
  split_ifs
  · exact ⟨hr,sub_nonneg.mpr le_rfl⟩
  · exact ⟨le_rfl,sub_nonneg.mpr hr⟩
  exact ⟨le_min hr (R.link_nn hx _ _),sub_nonneg.mpr (min_le_left _ _)⟩

theorem high_large (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (h : HighPair x s U V) (hv : v ∈ q.contributes) :
    q.largeRise s V v ≤ alpha thresholdQ (s.trial x).z * R.link V v := by
  have hz := paperPolicy.nonneg.trans (paperPolicy.ordered.trans (paperPolicy.ordered'.trans h.high))
  have hn := paperPolicy.theta_nn
  have hl := paperPolicy.theta_lt
  have ht := q.time_nn hx (mem_filter.mp hv).1 hs
  obtain ⟨h0,h1⟩ := alpha_interval hn hl hz h.top
  have hpos := mul_nonneg h0 (R.link_nn hx V v)
  rw [largeRise]
  split
  next hj =>
    split
    next he =>
      rcases le_or_gt (q.rise thresholdQ v s) 0 with h'|h'
      · exact h'.trans hpos
      obtain ⟨ha,hb⟩ := increase_bound hn hl (R.load_nn hx s v) h' hz hj he
        (link_to_end hx v h.right)
      exact (ha.trans hb).trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr h1) ht))
    exact hpos
  next hj =>
    rw [alpha_above hl (not_lt.mp hj) h.top,one_mul]
    exact min_le_right _ _

theorem high_small_contact (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (h : HighPair x s U V) (hv : v ∈ q.contributes) (hr : 0 < q.smallRise s V v) :
    R.graph.Adj U v ∧ 1-paperPolicy.κ₀ ≤ q.effectivePrior s V v + R.link U v ∧
      q.largeRise s V v ≤ R.link V v := by
  have hn := paperPolicy.theta_nn
  have hl := paperPolicy.theta_lt
  have hm := R.load_nn hx s v
  have h0 := (q.high_split_nn hx s V v).1
  have hh := sub_pos.mp hr
  have hpos := h0.trans_lt hh
  have ht := positive_increase hn hl hm hpos
  have hstep := h.split R (q.selected s hs) v
  have hsl := tau_slope hn hl hm (a := q.time v s.live)
  have hle : q.rise thresholdQ v s ≤ R.load s v :=
    max_le hm (sub_le_iff_le_add'.mpr hsl)
  obtain ⟨_,_,_,⟨_,ha⟩,he,_⟩ := mem_filter.mp hv
  rw [effectivePrior,largeRise]
  rw [largeRise] at hh
  split_ifs at hh ⊢
  · exact (lt_irrefl _ hh).elim
  · rename_i _ bad
    have hc : ∃ A ∈ s.ends, R.graph.Adj v A := by
      by_contra neg
      have hu := R.link_zero (show ¬ R.graph.Adj U v from fun e => neg ⟨U,h.left,e.symm⟩)
      have hw := R.link_zero (show ¬ R.graph.Adj V v from fun e => neg ⟨V,h.right,e.symm⟩)
      linarith only [hu,hw,hstep,hle,hpos]
    obtain ⟨A,hA,hadj⟩ := hc
    rcases ha.high_choice hx hq hs h.ends h.high h.large he h.small ht.le hA hadj with hu|hw
    · exact ⟨hu.1.symm,by rw [add_zero];exact hu.2,R.link_nn hx _ _⟩
    · exact (bad hw.2).elim
  · have hh' : R.link V v < q.rise thresholdQ v s :=
      (min_lt_iff.mp hh).resolve_left (lt_irrefl _)
    rw [min_eq_right hh'.le]
    have hu : R.graph.Adj v U := by
      by_contra neg
      have he' := R.link_zero (show ¬ R.graph.Adj U v from fun e => neg e.symm)
      linarith only [hh',hle,hstep,he']
    have ht' := (remainder_rise hn hl hm (R.link_nn hx V v) hh').1
    have hc := ha.small_total hx hq hs h.left h.high h.large he h.small hu
      (by linarith only [hstep,ht'])
    exact ⟨hu.symm,by linarith only [hc,hstep],le_rfl⟩

end Reservations.Bands.Region.Schedule
