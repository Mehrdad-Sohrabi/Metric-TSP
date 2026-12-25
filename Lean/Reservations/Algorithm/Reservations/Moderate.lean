import Reservations.PriceTour

/-!
# A concrete sufficient condition for the advertised saving

Restrict to parent cuts of excess at most 0.10. Count children of
excess at most 0.30 with exterior mass in [0.20,0.80]. If their total
price-weighted minimum of the exterior mass and its complement reaches
one 128th of the LP value, the nine-position construction beats the
stated ratio, at arbitrary depth.
-/
noncomputable section
namespace Reservations.Exterior
open Finset TSPGap RecursiveTSP.Pricing Exchange
open scoped Classical
set_option maxHeartbeats 1300000

namespace Single
theorem exp_line {b : ℝ} (hb : b ≤ 0.80) : 0.606 * (1.5-b) ≤ Real.exp (-b) := by
  have half : Real.exp ((1:ℝ)/2) ≤ 1/0.606 := by
    have hsq : Real.exp ((1:ℝ)/2) ^ 2 = Real.exp 1 := by
      rw [sq,← Real.exp_add]; norm_num
    nlinarith only [hsq,Real.exp_one_lt_d9]
  have hminus : 0.606 ≤ Real.exp (-(1:ℝ)/2) := by
    rw [neg_div,Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
    linarith
  have hpos : 1.5-b ≤ Real.exp (0.5-b) := by
    linarith only [Real.add_one_le_exp (0.5-b)]
  have h := mul_le_mul hminus hpos (by linarith) (Real.exp_pos _).le
  rw [← Real.exp_add,show -(1:ℝ)/2+(0.5-b) = -b by ring] at h
  exact h

theorem fraction_moderate {b u : ℝ} (h : 0.20 ≤ b) (hb : b ≤ 0.80) (hu : u+b ≤ 2.1) :
    0.29 - 0.195*b ≤ fraction b u - 1/2000000 := by
  have h3 := fraction_ge (b := b) (u := u) (k := 3) (by decide)
  norm_num [share] at h3
  have h4 := mul_le_mul_of_nonneg_left (show u ≤ 2.1-b by linarith)
    (show 0 ≤ (Real.exp (-b)+1)/2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left (exp_line hb)
    (show 0 ≤ 6-(2.1-b)/2 by linarith)
  have h6 := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hb)
  linarith only [h3,h4,h5,h6,h,hb]

theorem moderate_product {b : ℝ} (h : 0.20 ≤ b) (hb : b ≤ 0.80) :
    0.0865 * min b (1-b) ≤ (b-0.05)*(0.29-0.195*b)*(1-b) := by
  have hw : 0 ≤ 1-b := by linarith
  rcases le_total b 0.5 with le|ge
  · have h1 : 0.0865 * (2.5*b-0.25) ≤ (b-0.05)*(0.29-0.195*b) := by
      nlinarith only [h,le,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr le)]
    have h2 : b ≤ (2.5*b-0.25)*(1-b) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr le)]
    rw [min_eq_left (by linarith)]
    linarith only [h2,mul_le_mul_of_nonneg_right h1 hw]
  · have h1 : 0.0865 ≤ (b-0.05)*(0.29-0.195*b) := by
      nlinarith only [ge,hb,mul_nonneg (sub_nonneg.mpr ge) (sub_nonneg.mpr hb)]
    rw [min_eq_right (by linarith)]
    exact mul_le_mul_of_nonneg_right h1 hw

theorem moderate_bill {s b ρ e d u : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ ρ) (hr' : ρ ≤ 0.073)
    (h : 0.20 ≤ b) (hb : b ≤ 0.80) (hu : u+b ≤ 2.1) (he : e ≤ 0.10) (hd : d ≤ 0.30) :
    0.0129 * (s*min b (1-b)) ≤
    (1-e/2)*max 0 (b-e/2)*((fraction b u-1/2000000)*
      (2*max 0 (s*(1-b-2*ρ*(1-b+(e+d)/2))))/9) := by
  have hw : 0 ≤ 1-b := by linarith
  have hg : 0 ≤ 0.29-0.195*b := by linarith
  have h1 : 0.95 * (b-0.05) ≤ (1-e/2)*max 0 (b-e/2) :=
    mul_le_mul (by linarith) (le_max_of_le_right (by linarith)) (by linarith) (by linarith)
  have h2 : 0.708*(1-b) ≤ 1-b-2*ρ*(1-b+(e+d)/2) := by
    have hle : 1-b+(e+d)/2 ≤ 2*(1-b) := by linarith
    linarith only [mul_le_mul_of_nonneg_left hle hr,mul_le_mul_of_nonneg_right hr' hw]
  have h3 : 2*(s*(0.708*(1-b))) ≤ 2*max 0 (s*(1-b-2*ρ*(1-b+(e+d)/2))) :=
    mul_le_mul_of_nonneg_left (le_max_of_le_right (mul_le_mul_of_nonneg_left h2 hs)) (by norm_num)
  have h4 := fraction_moderate h hb hu
  have h5 := mul_le_mul h4 h3 (by positivity) (hg.trans h4)
  have h6 := mul_le_mul h1 (div_le_div_of_nonneg_right h5 (by norm_num : (0:ℝ) ≤ 9))
    (by positivity) ((show 0 ≤ 0.95*(b-0.05) by linarith).trans h1)
  apply le_trans _ h6
  have hv : 0 ≤ min b (1-b) := le_min (by linarith) hw
  linarith only [mul_le_mul_of_nonneg_left (moderate_product h hb) hs,mul_nonneg hs hv]

end Single

namespace Trees.RegionList
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {Q U : Shore (n+1)} (L : RegionList c x D)

theorem total_mass (hx : x ∈ subtourLP (n+1)) (hq : Q ∈ D) :
    (∑ V ∈ L.children Q, mass x Q V) ≤ cutSum x Q := by
  have hsep : (↑(L.children Q) : Set (Shore (n+1))).PairwiseDisjoint (outer Q) :=
    fun U hu V hv ne => outer_apart (L.child_sub hq hu) (L.siblings Q hq U hu V hv ne)
  have hsub : (L.children Q).biUnion (outer Q) ⊆ cutEdges Q := by
    intro f hf
    obtain ⟨V,hv,hf⟩ := mem_biUnion.mp hf
    exact outer_in_cut (L.child_sub hq hv) hf
  have eq : (∑ V ∈ L.children Q, mass x Q V) =
      ∑ V ∈ L.children Q, ∑ f ∈ outer Q V, x f :=
    sum_congr rfl fun _ hv => (outer_weight x (L.child_sub hq hv)).symm
  rw [eq,← sum_biUnion hsep]
  exact sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => hx.1 f

def moderate (Q : Shore (n+1)) :=
  (L.children Q).filter fun U =>
    slack x Q ≤ 0.10 ∧ slack x U ≤ 0.30 ∧ 0.20 ≤ mass x Q U ∧ mass x Q U ≤ 0.80

def weight (Q : Shore (n+1)) :=
  ∑ U ∈ L.moderate Q, L.price Q * min (mass x Q U) (1-mass x Q U)

theorem moderate_le (hx : x ∈ subtourLP (n+1)) (hr : L.ρ ≤ 0.073) (hq : Q ∈ D) :
    0.0129 * L.weight Q ≤ L.test Q := by
  by_cases h : slack x Q < 2
  · rw [test,ite_eq_left h,weight,mul_sum]
    have sub : L.moderate Q ⊆ L.children Q := filter_subset _ _
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sub ?_)
    · intro U hu
      obtain ⟨hc,he,hd,h1,h2⟩ := mem_filter.mp hu
      have hh := L.total_mass hx hq
      rw [← add_sum_erase _ _ hc] at hh
      have hrest : L.rest Q U + mass x Q U ≤ 2.1 := by
        unfold slack at he
        linarith only [hh,he,show L.rest Q U ≤ _ from min_le_right _ _]
      obtain ⟨d,_,_,hs,hrho⟩ := L.checked Q hq U hc
      have hs' : 0 ≤ L.price Q := hs.symm ▸ d.base
      have hr' : 0 ≤ L.ρ := hrho.symm ▸ d.extra
      exact Single.moderate_bill hs' hr' hr h1 h2 hrest he hd
    · intro U hu _
      have hγ : 0 ≤ L.coeff Q U - 1/2000000 := by linarith only [L.coeff_pos hq hu]
      have hp : 0 ≤ 1-slack x Q/2 := by linarith
      unfold childCredit repairValue
      positivity
  · have hm : L.moderate Q = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun U hu => ?_
      have := (mem_filter.mp hu).2.1
      linarith
    simp [weight,hm,test,h]

theorem moderate_tour (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (hr : L.ρ ≤ 0.073) :
    TourAt c (3/2*lpCost c x - 0.0129 * ∑ Q ∈ D, L.weight Q) := by
  refine (L.price_tour hn hc hx).mono (sub_le_sub_left ?_ _)
  rw [mul_sum]
  exact sum_le_sum fun Q hq => L.moderate_le hx hr hq

theorem moderate_target (hn : 2 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    (hr : L.ρ ≤ 0.073)
    (massive : lpCost c x ≤ 128 * ∑ Q ∈ D, L.weight Q) :
    DraftTour c x := by
  apply strict_of_uniform hc hx
  apply (L.moderate_tour hn hc hx hr).mono
  have h := mul_le_mul_of_nonneg_right margin_small.le (lp_nn hc hx)
  have h' : 0 ≤ (Column.margin:ℝ) := by
    exact_mod_cast (Column.division.1.trans Column.division.2.1).le
  unfold uniform
  linarith only [h,massive,lp_nn hc hx]

end Trees.RegionList
end Reservations.Exterior
