import Reservations.TightChild

/-!
# Conditional expected credit from the collision estimate

The same singleton endpoint serves every internal tree. The decrease
of the cut mean and the total decrease of the sublist means share a
single budget.
-/
noncomputable section
namespace Reservations.Exterior.Trees.RegionList
open Finset TSPGap RecursiveTSP.Pricing Exchange Incidence
open Reservations.Exterior.Trees.Count
open Conditioned Single
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {Q U : Shore (n+1)} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))

theorem tight_endpoints (hD : P.image Fin.castSucc ∈ D)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P ≤ 0.02) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    let Q := P.image Fin.castSucc
    let p := exitMean x μ P
    L.endpointTests Q (draws P hx μ hp) p (fun U => p*tightPay (mass x Q U))
      (fun _ => 0) (fun _ => 0) := by
  let Q := P.image Fin.castSucc
  let p := exitMean x μ P
  let q := draws P hx μ hp
  let m := means q Q
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (p_bounds hx μ hμ hP (by linarith)).1
  dsimp only
  intro S sub r hr
  have zero (i) (hi : i ∈ S) : r i = 0 := (hr i hi).elim id id
  have h := tight_hit hx μ hμ hP hp he S (outer Q)
    (fun i hi => outer_in_cut (L.child_sub hD (sub hi)))
    (fun i hi j hj ne => outer_apart (L.child_sub hD (sub hi))
      (L.siblings Q hD i (sub hi) j (sub hj) ne))
    (mass x Q) (fun i hi => (L.mean_interval hx hD (sub hi) μ hμ hP hp).2)
    (fun _ hi => L.mass_le hD (sub hi))
  have heq (z : Triple n) : hit S (exits Q z) r = hit S (exits Q z) (fun _ => 0) := by
    unfold hit
    exact congrArg (1 - ·) (prod_congr rfl (fun i hi => zero i (mem_filter.mp hi).1))
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left h hp0.le) ?_)
  · rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    change m i * payment (p*tightPay (mass x Q i)) 0 0 (r i) ≤ p*(m i * (0.4913-rate (mass x Q i)))
    rw [zero _ hi,payment,tightPay]
    linarith
  · exact le_of_eq (congrArg (p * ·) (congrArg q.avg (funext heq).symm))

include hx in
theorem tight_mean9 (hD : P.image Fin.castSucc ∈ D)
    (hu : U ∈ L.children (P.image Fin.castSucc))
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P ≤ 0.02) (hp : 0 < μ.probEvent (InducesTreeOn P))
    (hs : 0 < L.price (P.image Fin.castSucc)) (hr : L.ρ ≤ 0.0725)
    (hd : slack x U ≤ 0.284) :
    let Q := P.image Fin.castSucc
    let b := mass x Q U
    let r := (onRegion μ P hp).avg (fun S => L.full9 S Q U)
    2*L.price Q*(tightWidth b*(1-b)) ≤ r := by
  let Q := P.image Fin.castSucc
  let q := onRegion μ P hp
  let f := fun S => (deficit (core S) (Q \ U) : ℝ)
  let b := mass x Q U
  let s := L.price Q
  let r := q.avg (fun S => L.full9 S Q U)
  have b0 : 0 ≤ b := pairSum_nonneg hx.1 U Qᶜ
  have b1 : b ≤ 1 := L.mass_le hD hu
  have hs' : 0 < s := hs
  have hr0 : 0 ≤ L.ρ := by
    obtain ⟨d,_,_,_,e⟩ := L.checked _ hD U hu
    rw [e]; exact d.extra
  have h1 : 2*s*(1-b-2*L.ρ*(1-b+(slack x Q+slack x U)/2)) ≤ r := by
    have h : L.repairValue Q U ≤ r := L.repair_mean_lower hx hD hu μ hμ (by linarith : excess x P < 2) hp
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) h
  let w := 2*s*(1-b)
  have hw : 0 ≤ w := mul_nonneg (by positivity) (sub_nonneg.mpr b1)
  have point (S) : w - w*f S ≤ L.full9 S Q U := by
    change w - w*f S ≤ 2*max 0 (s*(1-b-2*L.ρ*f S))
    rcases Nat.eq_zero_or_pos (deficit (core S) (Q \ U)) with hz|hz
    · have he : f S = 0 := by simp [f,hz]
      rw [he]
      simp only [mul_zero,sub_zero]
      unfold w
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
    · have hp : 1 ≤ f S := by unfold f; exact_mod_cast (show 1 ≤ deficit (core S) (Q \ U) from hz)
      exact le_trans (sub_nonpos.mpr (le_mul_of_one_le_right hw hp))
        (mul_nonneg (by norm_num) (le_max_left _ _))
  have hh := q.avg_mono point
  rw [q.avg_sub (fun _ => w) (fun S => w*f S),q.avg_const,q.avg_smul _ f] at hh
  have hm : q.avg f ≤ 1-b+(slack x Q+slack x U)/2 := L.estimate_repairs hx hD hu μ hμ (by linarith : excess x P < 2) hp
  have h2 : 2*s*((1-b)*(b-(slack x Q+slack x U)/2)) ≤ r := by
    apply le_trans _ hh
    have hb := mul_le_mul_of_nonneg_left hm hw
    unfold w at hb ⊢
    linarith only [hb]
  refine le_trans (mul_le_mul_of_nonneg_left
    (tight_width b1 (show slack x Q ≤ 0.02 from he) hd hr0 hr) (by positivity : 0 ≤ 2*s)) ?_
  rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2*s)]
  exact max_le h2 h1

def tightComponent (x : Vec (n+1)) (Q U : Shore (n+1)) (m : ℝ) :=
  0.178*tau paperPolicy.θ (mass x Q U) - 0.178*(mass x Q U - m)

theorem tight_child_bound (hD : P.image Fin.castSucc ∈ D)
    (hu : U ∈ L.children (P.image Fin.castSucc))
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P ≤ 0.02) (hp : 0 < μ.probEvent (InducesTreeOn P))
    (hs : 0 < L.price (P.image Fin.castSucc)) (hr : L.ρ ≤ 0.0725)
    (hd : slack x U ≤ 0.284) :
    let Q := P.image Fin.castSucc
    let p := exitMean x μ P
    let m := means (draws P hx μ hp) Q U
    let r := (onRegion μ P hp).avg (fun S => L.full9 S Q U)
    2*L.price Q*tightComponent x Q U m ≤
      μ.probEvent (InducesTreeOn P)*(m*((tightPay (mass x Q U) - 1/1000000/p)*r)) := by
  let Q := P.image Fin.castSucc
  let m := means (draws P hx μ hp) Q U
  let r := (onRegion μ P hp).avg (fun S => L.full9 S Q U)
  let b := mass x Q U
  have he2 : excess x P < 2 := by linarith
  have hA : 0.99 ≤ μ.probEvent (InducesTreeOn P) := by
    linarith only [he,internal_probability hx μ P hP]
  have h0 : 0 ≤ m := sum_nonneg fun z _ =>
    mul_nonneg ((draws P hx μ hp).nonneg _) (Nat.cast_nonneg _)
  have h1 := (L.mean_interval hx hD hu μ hμ hP hp).2
  have h2 : 0 ≤ r := sum_nonneg fun z _ => mul_nonneg ((onRegion μ P hp).nonneg _)
      (mul_nonneg (by norm_num) (le_max_left _ _))
  exact tight_child (p_bounds hx μ hμ hP he2).1 hA h0 h1 (L.mass_le hD hu) hs.le h2
    (L.tight_mean9 hx hD hu μ hμ hP he hp hs hr hd)

end Reservations.Exterior.Trees.RegionList
