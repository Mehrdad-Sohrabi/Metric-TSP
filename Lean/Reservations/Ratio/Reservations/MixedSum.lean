import Reservations.MixedOffset
import Reservations.SmallActual

/-!
# The ordinary mixed quotient with selective deductions

The direct multiplier C0 is kept on high-excess mixed rows. This
requires the explicit surcharge only at the two target intervals.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore n} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x))

def added (P : Shore n) := ∑ U ∈ listAt L P, surcharge (share P x U)

def gapJ (P : Shore n) := ∑ U ∈ listAt L P,
  lossJ .combined (share P x U) (touchingGain ν P U+excess x U/2)

def gapL (P : Shore n) := ∑ U ∈ listAt L P,
  lossL .combined (share P x U) (excess x P)

include hx in
theorem added_bounds (hD : castShore P ∈ D) :
    0 ≤ added L P ∧ added L P ≤ 0.0339*(2+excess x P) := by
  have hh (U) (_ : U ∈ listAt L P) := surcharge_bounds
    (show 0 ≤ share P x U from pairSum_nonneg hx.1 _ _)
  exact ⟨sum_nonneg (fun U hu => (hh U hu).1),
    (sum_le_sum fun U hu => (hh U hu).2).trans
      ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left (all_shares L hx hD)
        (by norm_num)))⟩

include hx in
theorem gap_nn (h : eligible L P) :
    0 ≤ gapJ L ν P ∧ 0 ≤ gapL L P := by
  refine ⟨sum_nonneg (fun U _ => ?_),sum_nonneg (fun U _ => ?_)⟩
  · exact mul_nonneg (j_nonneg _) (le_max_left _ _)
  · exact mul_nonneg (charge_bounds true _).1 (le_max_left _ _)

theorem selective_sum (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P ≤ 0.4) :
    let p := exitMean x ν P
    let E := excess x P
    let ξ := 2+E-p
    (1-E/2)*(demandAt L .combined P-ξ-
      (s0*E+tollAt L true P+gapJ L ν P+gapL L P+added L P))/(2+E-ξ) ≤
      3/4*cr .mixed*scoreAt L hx ν .combined P hp := by
  intro p E ξ
  let S := listAt L P
  let z := share P x
  let m := prob hx ν P hp
  let u := excess x
  let v := touchingGain ν P
  let Y := value L hx ν .combined P hp
  let C := 3/4*cr .mixed
  let d := fun U => costs true (z U) (u U) (v U) E + surcharge (z U)
  have he2 : excess x P < 2 := by linarith
  have hs : Stage.combined.allowed (excess x P) := he
  have hc (U) (hU : U ∈ S) :=
    actual_child L hx ν hν h.1 he2 hp h.2.1 h.2.2.1 hU (h.2.2.2 U hU) hs
  have h0 (U) (_ : U ∈ S) : 0 ≤ z U := pairSum_nonneg hx.1 _ _
  have h1 (U) (hu : U ∈ S) : z U ≤ 1 := L.mass_le h.1 (from_list L h.1 hu).1
  have hh (U) (hu : U ∈ S) : m U ≤ z U :=
    (L.mean_interval hx h.1 (from_list L h.1 hu).1 ν hν hP hp).2
  have hu (U) (hU : U ∈ S) : 0 ≤ u U := eligible.nn L hx h U hU
  have hv (U) (hU : U ∈ S) : 0 ≤ v U ∧ 2*v U ≤ E := touched L hx ν hν h he2 U hU
  have hd (U) (hU : U ∈ S) : 0 ≤ d U := add_nonneg
    (cost_nn _ (h1 U hU) (hu U hU) (hv U hU).1 _) (surcharge_bounds (h0 U hU)).1
  have point (U) (hU : U ∈ S) : ω .mixed (z U)+z U*0-d U ≤ C*z U*Y U := by
    rw [mul_zero,add_zero]
    rcases (h0 U hU).eq_or_lt with hz|hz
    · have hw : ω .mixed (z U) ≤ z U := price_le .combined _
      rw [show C*z U*Y U = 0 by rw [← hz,mul_zero,zero_mul]]
      linarith only [hw,hz,hd U hU]
    have hcap : v U + u U/2 ≤ maxX .mixed :=
      cap_le hs (h.2.2.2 U hU) (hv U hU).2
    exact selective_child hz (h1 U hU) (hu U hU) (hv U hU).1 (hv U hU).2 hcap
      ((hc U hU).2 hz)
  have hsum := weight_sum S m z (fun U => ω .mixed (z U)) d (fun _ => 0) Y C ξ
    (fun _ _ => prob_nn _ _ _ _) hh (fun _ _ => price_le .combined _) hd point
    (losses L hx ν hν h hP hp)
  have ht : (∑ U ∈ S, costs true (z U) (u U) (v U) E) ≤
      s0*E+tollAt L true P+gapL L P+gapJ L ν P := cost_sum (s:=.combined) S z u v
    (touching_gain_sum hx ν hν P hP he2 S (list_disjoint L h.1))
  have hcost : (∑ U ∈ S, d U) ≤ s0*E+tollAt L true P+gapJ L ν P+gapL L P+added L P := by
    unfold d
    rw [sum_add_distrib]
    change _ + added L P ≤ _
    linarith only [ht]
  simp only [mul_zero,sum_const_zero,add_zero] at hsum
  have hY : 0 ≤ ∑ U ∈ S, m U*Y U := sum_nonneg fun U hU =>
    mul_nonneg (prob_nn _ _ _ _) (hc U hU).1
  have p0 : 0 < p := (by norm_num : (0:ℝ) < 2).trans_le (p_bounds hx ν hν hP he2).1
  have c0 : 0 ≤ C := mul_nonneg (by norm_num) (cr_pos _)
  rw [show 2+E-ξ = p by unfold ξ; ring]
  exact quotient p0 (internal_probability hx ν P hP) he2.le
    (mul_nonneg (mul_nonneg c0 hp.le) hY) ((sub_le_sub le_rfl hcost).trans hsum)

end Reservations.Exterior.Controls.Region.Stage
