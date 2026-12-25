import Reservations.CloudWallSparse
/-! The unrestricted selective tariff pays the mixed demand, with a
credit in the upper part of the middle interval. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore n} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x))

include hx in
theorem lower_gap (h : eligible L P) (hi : excess x P ≤ 0.4) :
    gapL L P ≤ 0.13*max 0 (excess x P-0.31) := by
  let S := listAt L P
  let F := S.filter fun U => 0.45 < share P x U
  have big : (F.card:ℝ)*0.45 ≤ ∑ U ∈ F, share P x U := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun U hu => (mem_filter.mp hu).2.le
  have cap := (sum_le_sum_of_subset_of_nonneg (show F ⊆ S from filter_subset _ _)
    (fun U _ _ => show 0 ≤ share P x U from pairSum_nonneg hx.1 _ _)).trans (all_shares L hx h.1)
  have few : F.card ≤ 5 := by
    by_contra! many
    have a : (6:ℝ) ≤ F.card := by exact_mod_cast (show 6 ≤ F.card by omega)
    linarith only [a,big,cap,hi]
  have sub : F ⊆ S := filter_subset _ _
  have eq : gapL L P = ∑ U ∈ F, lossL .combined (share P x U) (excess x P) := by
    refine (sum_subset sub ?_).symm
    intro U hu hU
    have small : share P x U ≤ 0.45 :=
      le_of_not_gt fun b => hU (mem_filter.mpr ⟨hu,b⟩)
    simp [lossL,charge,chargeL,Stage.mix,small]
  rw [eq]
  have floor : 0 ≤ max 0 (excess x P-0.31) := le_max_left _ _
  calc
    _ ≤ ∑ _U ∈ F, (0.026*max 0 (excess x P-0.31)) := by
      refine sum_le_sum fun U _ => ?_
      rw [lossL]
      exact mul_le_mul_of_nonneg_right (charge_bounds _ _).2 floor
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      have bound : (F.card:ℝ) ≤ 5 := by exact_mod_cast few
      exact mul_le_mul_of_nonneg_right (by linarith only [bound]) floor

def apart (U V : Shore (n+1)) (i : Shore n) := castShore i ≠ U ∧ castShore i ≠ V

theorem sparse_quote (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (lo : (Column.y:ℝ) < excess x P) (hi : excess x P ≤ 0.312)
    {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 0.295) (small : demandAt L .combined P ≤ excess x P + 2*z)
    (U V : Shore (n+1)) {p q : ℝ} (pq : p+q ≤ z)
    (p0 : ∀ i ∈ listAt L P, castShore i = U → 1-share P x i ≤ p)
    (q0 : ∀ i ∈ listAt L P, castShore i = V → 1-share P x i ≤ q)
    (large : ∀ i ∈ listAt L P, ¬apart U V i → 0.70 ≤ share P x i)
    (mass : ∑ i ∈ (listAt L P).filter (apart U V), share P x i ≤ excess x P+z)
    {loss : ℝ} (nn : 0 ≤ loss) (cap : loss ≤ excess x P/2)
    (paid : ∑ i ∈ (listAt L P).filter (apart U V), (share P x i - prob hx ν P hp i) ≤ loss) :
    let E := excess x P
    let a := needsCharge (listAt L P) (apart U V) (share P x)
    (a → 0.335 < E+z) ∧
    demandAt L .combined P + narrowGain E z loss a ≤
      (Column.r0:ℝ)*(3/4*cr .mixed*scoreAt L hx ν .combined P hp) +
        mixedBill E + tollAt L true P := by
  intro E a
  let S := listAt L P
  let b := share P x
  let m := prob hx ν P hp
  let u := excess x
  let v := touchingGain ν P
  let Y := value L hx ν .combined P hp
  let C := 3/4*cr .mixed
  let meanP := exitMean x ν P
  let ξ := 2+E-meanP
  let A := demandAt L .combined P
  let ℓ := E/2-0.75*(E/2-loss)
  let T := residualRate E z a (tollAt L true P) (gapJ L ν P) (gapL L P)
  have he : excess x P ≤ 0.4 := by linarith only [hi]
  have he2 : excess x P < 2 := by linarith
  have he0 : 0 ≤ E := excess_nn hx P hP
  have hs : Stage.combined.allowed (excess x P) := he
  have hc (i) (hU : i ∈ S) :=
    actual_child L hx ν hν h.1 he2 hp h.2.1 h.2.2.1 hU (h.2.2.2 i hU) hs
  have h0 (i) (_ : i ∈ S) : 0 ≤ b i := pairSum_nonneg hx.1 _ _
  have h1 (i) (hu : i ∈ S) : b i ≤ 1 := L.mass_le h.1 (from_list L h.1 hu).1
  have hh (i) (hu : i ∈ S) : m i ≤ b i :=
    (L.mean_interval hx h.1 (from_list L h.1 hu).1 ν hν hP hp).2
  have hv (i) (hU : i ∈ S) : 0 ≤ v i ∧ 2*v i ≤ E := touched L hx ν hν h he2 i hU
  have total : ∑ i ∈ S, v i ≤ E := touching_gain_sum hx ν hν P hP he2 S (list_disjoint L h.1)
  refine ⟨charge_threshold S (apart U V) b h0 mass,?_⟩
  have rate := incoming_cost S castShore U V v b cast_inj a hz he0 pq p0 q0 h1 hv total
  have bound : (∑ i ∈ S, (costs true (b i) (u i) (v i) E - s0*v i +
      sideRate z (b i) a (apart U V i)*v i)) + targetFee E z a ≤ T := by
    change _ ≤ s0*E-savingRate z a*(E/2) + (∑ i ∈ S, fee true (b i) (u i)) +
      (∑ i ∈ S, lossJ .combined (b i) (v i+u i/2)) +
      (∑ i ∈ S, lossL .combined (b i) E) + targetFee E z a
    simp only [costs,lossL,lossJ,Stage.mix,sum_add_distrib,sum_sub_distrib]
    unfold apart
    linarith only [rate]
  have price : A-(ξ+ℓ)/2 - T ≤ C * ∑ i ∈ S, m i*Y i := by
    refine (sub_le_sub le_rfl bound).trans ?_
    exact sparse_price S (apart U V) m b he0 hi hz hu cap (fun _ _ => prob_nn _ _ _ _)
      hh h1 large mass paid (losses L hx ν hν h hP hp) u v Y
      (fun i hi => ⟨eligible.nn L hx h i hi,h.2.2.2 i hi⟩) hv (fun i hi => (hc i hi).2)
  have hY : 0 ≤ ∑ i ∈ S, m i*Y i := sum_nonneg fun i hi =>
    mul_nonneg (prob_nn _ _ _ _) (hc i hi).1
  have pos : 0 < meanP := (by norm_num : (0:ℝ) < 2).trans_le (p_bounds hx ν hν hP he2).1
  have c0 : 0 ≤ C := mul_nonneg (by norm_num) (cr_pos _)
  have bill : (1-E/2)*(A-(ξ+ℓ)/2-T)/(2+E-ξ) ≤ C*scoreAt L hx ν .combined P hp := by
    rw [show 2+E-ξ = meanP by unfold ξ; ring]
    exact quotient pos (internal_probability hx ν P hP) he2.le (mul_nonneg (mul_nonneg c0 hp.le) hY) price
  obtain ⟨hj,hl⟩ := gap_nn L hx ν h
  have fee0 := toll_nn L hx h true
  have tn : 0 ≤ T := by
    have add := (target_bounds he0 hz a).1
    have sn : savingRate z a ≤ 0.214 := by
      unfold savingRate
      split
      · exact max_le (by norm_num) ((min_le_left _ _).trans (by linarith only [hz]))
      norm_num
    have price0 : 0 ≤ s0*E-savingRate z a*(E/2) := by
      linarith only [mul_le_mul_of_nonneg_right sn he0,
        mul_le_mul_of_nonneg_right (show 0.107 ≤ s0 by norm_num [s0,φ]) he0]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg price0 fee0) hj) hl) add
  have hQ := mul_nonneg mixedRate_nn (mul_nonneg c0 (score_nn L hx ν hν h hP hp he2 hs))
  apply narrow_quote lo hi hz hu small cap fee0 hQ
    (fun t => (above_gap L hx ν hν h he t).1) (lower_gap L hx h he) (no_gap L hx ν hν h he)
  have a1 : A ≤ 1 := by unfold A;linarith only [small,hi,hu]
  have l0 : 0 ≤ ℓ := by unfold ℓ;linarith only [he0,nn]
  have k := weighted_substitute he0 he2.le (show ξ ≤ E/2 by
      unfold ξ meanP E; linarith only [(attachment_interval hx ν hν P hP he2).1])
    a1 tn l0 bill _ mixedRate_nn
  rw [show (E/2-ℓ)/2 = 0.375*(E/2-loss) by unfold ℓ;ring] at k
  exact k

end Reservations.Exterior.Controls.Region.Stage
#print axioms Reservations.Exterior.Controls.Region.Stage.sparse_quote
