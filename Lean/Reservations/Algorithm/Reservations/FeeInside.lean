import Reservations.LinearShare

/-!
# Turning the scalar estimate into an actual child credit

Even when the exterior mass is close to one, the event of zero repairs
preserves a fixed fraction of the reservation. We combine this with
the direct affine repair estimate.
-/
noncomputable section
namespace Reservations.Exterior.Trees.RegionList
open Finset TSPGap RecursiveTSP.Pricing Exchange Incidence
open Reservations.Exterior.Trees.Count
open Conditioned
open scoped Classical
set_option maxHeartbeats 1700000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {Q U : Shore (n+1)} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))

include hx in
theorem slack_nn (hP : P.Nonempty) : 0 ≤ slack x (P.image Fin.castSucc) :=
  sub_nonneg.mpr (hx.2.2 _ (hP.image _)
    (fun h => last_not_mem P (h.symm ▸ mem_univ _)))

include hx in
theorem mean9_lower (hD : P.image Fin.castSucc ∈ D)
    (hu : U ∈ L.children (P.image Fin.castSucc))
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P < 2) (hp : 0 < μ.probEvent (InducesTreeOn P))
    (hs : 0 < L.price (P.image Fin.castSucc)) (hr : L.ρ ≤ 0.073)
    (hd : slack x U ≤ 0.284) :
    let Q := P.image Fin.castSucc
    let b := mass x Q U
    let r := (onRegion μ P hp).avg (fun S => L.full9 S Q U)
    2*L.price Q*(0.71*(1-b) - 0.073*slack x Q) ≤ r := by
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
    have h : L.repairValue Q U ≤ r := L.repair_mean_lower hx hD hu μ hμ he hp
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
  have hm : q.avg f ≤ 1-b+(slack x Q+slack x U)/2 := L.estimate_repairs hx hD hu μ hμ he hp
  have h2 : 2*s*((1-b)*(b-(slack x Q+slack x U)/2)) ≤ r := by
    apply le_trans _ hh
    have hb := mul_le_mul_of_nonneg_left hm hw
    unfold w at hb ⊢
    linarith only [hb]
  have hh' : 0 < 2*s := by positivity
  have hs0 : 0 ≤ slack x Q := slack_nn hx hP
  have final := Single.repair_floor b0 b1 hs0 hd hr0 hr
    ((le_div_iff₀ hh').mpr (by rw [mul_comm]; exact h1 : _ * (2*s) ≤ r))
    ((le_div_iff₀ hh').mpr (by rw [mul_comm]; exact h2 : _ * (2*s) ≤ r))
  exact (mul_comm _ _).trans_le ((le_div_iff₀ hh').mp final)

def fee (Q : Shore (n+1)) :=
  ∑ U ∈ L.children Q, tau paperPolicy.θ (mass x Q U)

def chargePart (x : Vec (n+1)) (Q U : Shore (n+1)) (m : ℝ) :=
  0.0979*tau paperPolicy.θ (mass x Q U) - 0.21*(mass x Q U - m) -
    0.081*slack x Q*m

theorem child_fee (hD : P.image Fin.castSucc ∈ D)
    (hu : U ∈ L.children (P.image Fin.castSucc))
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P < 2) (hp : 0 < μ.probEvent (InducesTreeOn P))
    (hs : 0 < L.price (P.image Fin.castSucc)) (hr : L.ρ ≤ 0.073)
    (hd : slack x U ≤ 0.284) :
    let Q := P.image Fin.castSucc
    let p := exitMean x μ P
    let m := means (draws P hx μ hp) Q U
    let r := (onRegion μ P hp).avg (fun S => L.full9 S Q U)
    (2*L.price Q)*chargePart x Q U m ≤
      m * ((L.coeff Q U - 1/1000000/p)*r) := by
  let Q := P.image Fin.castSucc
  let m := means (draws P hx μ hp) Q U
  have hrest : L.rest Q U + mass x Q U ≤ 2+slack x Q := by
    have h := L.total_mass hx hD
    rw [← add_sum_erase _ _ hu] at h
    have hm : L.rest Q U ≤ ∑ V ∈ (L.children Q).erase U, mass x Q V := min_le_right _ _
    unfold slack Q at *
    linarith only [h,hm]
  have h0 : 0 ≤ m := sum_nonneg fun z _ =>
    mul_nonneg ((draws P hx μ hp).nonneg _) (Nat.cast_nonneg _)
  have h1 := (L.mean_interval hx hD hu μ hμ hP hp).2
  have h2 : 0 ≤ (onRegion μ P hp).avg (fun S => L.full9 S Q U) :=
    sum_nonneg fun z _ => mul_nonneg ((onRegion μ P hp).nonneg _)
      (mul_nonneg (by norm_num) (le_max_left _ _))
  exact Single.child_linear h0 h1 (L.mass_le hD hu) (slack_nn hx hP) hrest
    (min_le_left _ _) (p_bounds hx μ hμ hP he).1 hs.le h2
    (L.mean9_lower hx hD hu μ hμ hP he hp hs hr hd)

end Reservations.Exterior.Trees.RegionList
