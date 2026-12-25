import Reservations.SiteHighPrice

/-! # The lower-rate outgoing pool at the large member (§12, first branch)
Through z = 1/2 the unused large allowance and at most one outgoing
direction earn γ(1−z). The proof uses actual positive charges and the
prior left over by (pair:inc), including the empty-assignment case.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Incidence Grid Laminar
set_option maxHeartbeats 1700000

theorem alpha_below_mono {u z : ℝ} (_hu : 0 ≤ u) (hz : z < 1) (h : u ≤ z) :
    alpha thresholdQ u ≤ alpha thresholdQ z := by
  have hu' := h.trans_lt hz
  rw [Incidence.alpha,Incidence.alpha,ite_eq_right hu'.ne,ite_eq_right hz.ne]
  refine min_le_min le_rfl ((div_le_div_iff₀ (sub_pos.mpr hu') (sub_pos.mpr hz)).mpr ?_)
  have hq := odds_nonneg paperPolicy.theta_nn paperPolicy.theta_lt
  linarith only [mul_le_mul_of_nonneg_left h hq]

theorem lower_large_rates {z : ℝ} (hz : paperPolicy.fH ≤ z) (hh : z ≤ 1/2) :
    (Column.gamma:ℝ) ≤ (Column.cQ:ℝ)*(1-alpha thresholdQ z) ∧
    (Column.gamma:ℝ)*(1-z) ≤ (Column.cQ:ℝ)*alpha thresholdQ z*(1+z) := by
  have h0 : (0:ℝ) ≤ Column.fH := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.fH)
  have hγ : (0:ℝ) ≤ Column.gamma := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.gamma)
  have hQ : (0:ℝ) ≤ Column.cQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.cQ)
  change (Column.fH:ℝ) ≤ z at hz
  have hz0 := h0.trans hz
  have hz' : z < 1 := by linarith only [hh]
  have hlow := alpha_below_mono h0 hz' hz
  have hhigh := alpha_below_mono hz0 (by norm_num : (1:ℝ)/2 < 1) hh
  have h1 := Grid.sc_le (by decide +kernel : Column.gamma ≤ Column.cQ*(1-Sites.α 0.5))
  have h2 := Grid.sc_le (by decide +kernel : Column.gamma*(1-Sites.fH) ≤
    Column.cQ*Sites.α Sites.fH*(1+Sites.fH))
  rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Assembly.high_alpha_cast (by decide +kernel :
    (0.5:ℚ) ≤ 1),show ((0.5:ℚ):ℝ) = 1/2 by norm_num] at h1
  simp only [Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_one,
    Assembly.high_alpha_cast (by decide +kernel : Column.fH ≤ 1), show Sites.fH = Column.fH from rfl] at h2
  constructor
  · exact h1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hhigh _) hQ)
  have ha := (alpha_interval paperPolicy.theta_nn paperPolicy.theta_lt hz0 hz'.le).1
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hz 1) hγ).trans (h2.trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hlow hQ) (add_le_add_right hz _)
    (add_nonneg zero_le_one h0) (mul_nonneg hQ ha)

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V v : Piece n}

def LargeOffer (s : Step n) (V : Piece n) (p : ℝ) : Prop :=
  (p = 0 ∧ q.largeTotal s V = 0) ∨
    ∃ v ∈ q.highPositive s, 0 < q.largeRise s V v ∧
      p = 1-(s.trial x).z-q.time v s.live ∧ 0 < p ∧
      ∃ (A : Adjacency d) (portion : Label n → ℝ),
        A.parent = R ∧ A.U = V ∧ A.V = v ∧ ExactDirection A p portion

theorem lower_large_pool (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (h : HighPair x s U V) (hh : (s.trial x).z ≤ 1/2) :
    ∃ p, q.LargeOffer s V p ∧
      (Column.cQ:ℝ)*q.largeTotal s V + (Column.gamma:ℝ)*(1-(s.trial x).z) ≤
        (Column.cQ:ℝ)*alpha thresholdQ (s.trial x).z*(q.highCapacity s + (cutSum x V-2)) +
          (Column.gamma:ℝ)*p := by
  have hQ : (0:ℝ) ≤ Column.cQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.cQ)
  have hz0 := paperPolicy.nonneg.trans (paperPolicy.ordered.trans (paperPolicy.ordered'.trans h.high))
  have hn := paperPolicy.theta_nn
  have hl := paperPolicy.theta_lt
  have ha := (alpha_interval hn hl hz0 h.top).1
  obtain ⟨h1,h2⟩ := lower_large_rates h.high hh
  by_cases he : ∃ v ∈ q.highPositive s, 0 < q.largeRise s V v
  · obtain ⟨v,hv,hr⟩ := he
    obtain ⟨hv',hrise⟩ := mem_filter.mp hv
    have hm := R.load_nn hx s v
    have hf := (mem_filter.mp hv').1
    have ht := q.time_nn hx hf hs
    have ht' := positive_increase hn hl hm hrise
    have hj : (s.trial x).z < 1-thresholdQ := hh.trans_lt (by
      change (1:ℝ)/2 < 1-(Column.theta:ℝ)
      have h := Grid.sc_lt (by decide +kernel : (1:ℚ)/2 < 1-Column.theta)
      push_cast at h
      exact h)
    have hmass : 1-(s.trial x).z ≤ q.time v s.live + R.link V v := by
      by_contra hno
      rw [largeRise,ite_eq_left hj,ite_eq_right hno] at hr
      exact lt_irrefl _ hr
    let p := 1-(s.trial x).z-q.time v s.live
    have hp : 0 < p := by unfold p; linarith only [ht',hj]
    have hp1 : p ≤ 1 := by unfold p; linarith only [hz0,ht]
    have hpv : p ≤ R.link V v := by unfold p; linarith only [hmass]
    have hadj : R.graph.Adj V v := by
      by_contra hh
      exact hp.not_ge (hpv.trans_eq (R.link_zero hh))
    have hvv := (q.selected s hs).toAvailable
    let A : Adjacency d := ⟨R,V,v,hvv.sub (Step.ends_sub hvv h.right),q.final_sub hf,hadj⟩
    obtain ⟨a,ha'⟩ := exactDirection hx A hp.le hp1 hpv
    refine ⟨p,.inr ⟨v,hv,hr,rfl,hp,A,a,rfl,rfl,rfl,ha'⟩,?_⟩
    have save : (1-alpha thresholdQ (s.trial x).z)*q.time v s.live ≤
        alpha thresholdQ (s.trial x).z*R.link V v - q.largeRise s V v := by
      rw [largeRise,ite_eq_left hj,ite_eq_left hmass]
      obtain ⟨h₁,h₂⟩ := increase_bound hn hl hm hrise hz0 hj hmass (link_to_end hx v h.right)
      exact le_sub_comm.mp (h₁.trans h₂)
    have total := save.trans (single_le_sum (s := q.highPositive s)
      (f := fun B => alpha thresholdQ (s.trial x).z * R.link V B - q.largeRise s V B)
      (fun B hb => sub_nonneg.mpr (q.high_large hx hs h (mem_filter.mp hb).1)) hv)
    rw [sum_sub_distrib,← mul_sum] at total
    have cap := mul_le_mul_of_nonneg_left (q.high_capacity hx hs h.right) ha
    have gain := mul_le_mul_of_nonneg_right h1 ht
    unfold largeTotal p
    linarith only [gain,mul_le_mul_of_nonneg_left total hQ,mul_le_mul_of_nonneg_left cap hQ]
  have hem : q.largeTotal s V = 0 := by
    exact sum_eq_zero fun v hv => le_antisymm (not_lt.mp fun hr => he ⟨v,hv,hr⟩)
      (q.high_split_nn hx s V v).1
  refine ⟨0,.inl ⟨rfl,hem⟩,?_⟩
  have hv := (q.selected s hs).toAvailable
  have hex := R.child_excess hx (hv.sub (Step.ends_sub hv h.right))
  have hb : 1+(s.trial x).z ≤ q.highCapacity s + (cutSum x V-2) := by
    unfold highCapacity
    split <;> linarith only [hn,hex]
  rw [hem,mul_zero,mul_zero,zero_add,add_zero]
  exact h2.trans (mul_le_mul_of_nonneg_left hb (mul_nonneg hQ ha))

end Reservations.Bands.Region.Schedule

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Bands.Region.Schedule
set_option maxHeartbeats 1200000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem large_pool_at (i : Fin L.m) (h : highSingle L i) (hh : highLower L rx i = true) :
    ∃ p, (L.localPlan (L.site i)).LargeOffer (L.step i) (largerEnd L i) p ∧
      (gamma:ℝ)*(1-(L.trial i).z) ≤ highUnused L rx i + (gamma:ℝ)*p := by
  have hz : (L.trial i).z ≤ 1/2 := by
    have hh' := Grid.sc_le (of_decide_eq_true hh : exactRate L rx i ≤ 0.5)
    rw [exactRate_cast,show ((0.5:ℚ):ℝ) = 1/2 by norm_num] at hh'
    exact hh'
  obtain ⟨p,hp,hb⟩ := (L.localPlan _).lower_large_pool hx (L.in_plan i) (high_pair L i h) hz
  refine ⟨p,hp,?_⟩
  rw [← highM_cast L rx i,(largerEnd_spec L i).2] at hb
  have he := mul_le_mul_of_nonneg_right (highA_min L i h) (high_small_nn L i)
  change (cQ:ℝ)*highLargeInc L i + (gamma:ℝ)*(1-(L.trial i).z) ≤
    highA L i*((highM L rx i:ℝ)+largeEx L i) + (gamma:ℝ)*p at hb
  rw [highUnused,← small_add_large]
  linarith only [hb,he]

end Reservations.Assembly
