import Reservations.TariffRow

/-!
# Summing the actual regional scores

The mass decrease is the decrease in the whole cut mean. It is shared
by all children and paid only once. The result keeps the two mixed
charges, which vanish in the nonmixed rows.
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

include hx in
theorem excess_nn (P : Shore n) (hP : P.Nonempty) :
    0 ≤ excess x P :=
  sub_nonneg.mpr (hx.2.2 _ (hP.image _) (fun k => last_not_mem P (k.symm ▸ mem_univ _)))

theorem available (hD : castShore P ∈ D) (U) (hu : U ∈ listAt L P) :
    ∃ d : Candidate c x, d.P = P ∧ d.U = U := by
  obtain ⟨_,d,hp,hu,_⟩ := from_list L hD hu
  exact ⟨d,hp,hu⟩

def adjustedLoss (s : Stage) (P : Shore n) :=
  (∑ U ∈ listAt L P, lossJ s (share P x U) (touchingGain ν P U+excess x U/2))+
  ∑ U ∈ listAt L P, lossL s (share P x U) (excess x P)

theorem loss_plain {s : Stage} (hm : s.mix = false) (P : Shore n) :
    adjustedLoss L ν s P = 0 := by
  simp [adjustedLoss,lossJ,lossL,charge,hm]

theorem gained (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P < 2) {s : Stage} (a : s.allowed (excess x P)) :
    let p := exitMean x ν P
    let E := excess x P
    let ξ := 2+E-p
    (1-E/2)*(demandAt L s P-ξ-(s0*E+tollAt L s.mix P+adjustedLoss L ν s P))/(2+E-ξ) ≤
      3/4*s.multiplier E*scoreAt L hx ν s P hp := by
  intro p E ξ
  have ys (U) (hu : U ∈ listAt L P) :=
    actual_child L hx ν hν h.1 he hp h.2.1 h.2.2.1 hu (h.2.2.2 U hu) a
  have hf := family_price P hx ν hν hP he (listAt L P) (available L h.1)
    (list_disjoint L h.1) a (value L hx ν s P hp)
    h.2.2.2 (fun U hu => (ys U hu).1) (fun U hu => (ys U hu).2)
  have bonus : 0 ≤ ∑ U ∈ listAt L P, prob hx ν P hp U*s.incrementAt (share P x U) :=
    sum_nonneg fun _ _ => mul_nonneg (prob_nn hx ν hp _) (increment_nn _ _)
  rw [show 2+E-ξ = p by unfold ξ; ring]
  refine le_trans ?_ hf
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (show 0 ≤ 1-E/2 from by linarith only [show E < 2 from he]))
      (le_trans (by norm_num : (0:ℝ) ≤ 2) (p_bounds hx ν hν hP he).1)
  refine le_trans ?_ (le_add_of_nonneg_right bonus)
  unfold demandAt tollAt adjustedLoss
  dsimp only [p,E,ξ]
  exact le_of_eq (by ring)

theorem paid_plain (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P < 2) {s : Stage} (a : s.allowed (excess x P)) (hm : s.mix = false)
    (r : ℝ) (hr : 0 ≤ r) :
    Score.scale r (excess x P)*(demandAt L s P-excess x P/2-(s0*excess x P+tollAt L false P)) ≤
      r*(3/4*s.multiplier (excess x P)*scoreAt L hx ν s P hp) := by
  have hh := gained L hx ν hν h hP hp he a
  dsimp only at hh
  rw [loss_plain L ν hm P,add_zero,hm] at hh
  have ht : 0 ≤ s0*excess x P+tollAt L false P := add_nonneg
    (mul_nonneg (by norm_num [s0,φ]) (excess_nn hx P hP)) (toll_nn L hx h false)
  exact substitute (excess_nn hx P hP) he.le
    (by linarith only [(attachment_interval hx ν hν P hP he).1])
    (demand_bound L hx h.1 s) ht hh r hr

include hx in
theorem last_weight (hD : castShore P ∈ D) :
    demandAt L .ordinary P-(2+excess x P-demandAt L .ordinary P)/2 ≤ demandAt L .last P := by
  have h : (∑ U ∈ listAt L P, share P x U) ≤ 2+excess x P := all_shares L hx hD
  have he : demandAt L .last P = demandAt L .ordinary P -
      ((∑ U ∈ listAt L P, share P x U)-demandAt L .ordinary P)/2 := by
    simp only [demandAt,priceAt,sum_sub_distrib,← sum_div]
  rw [he]
  linarith only [h]

end Reservations.Exterior.Controls.Region.Stage
