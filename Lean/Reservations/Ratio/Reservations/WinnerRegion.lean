import Reservations.Winner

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

theorem winner_endpoints (hD : P.image Fin.castSucc ∈ D)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P < 2) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    let Q := P.image Fin.castSucc
    let p := exitMean x μ P
    L.endpointTests Q (draws P hx μ hp) p (fun U => p*winner (mass x Q U) p)
      (fun _ => 0) (fun _ => 0) := by
  let Q := P.image Fin.castSucc
  let p := exitMean x μ P
  let q := draws P hx μ hp
  let m := means q Q
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (p_bounds hx μ hμ hP he).1
  dsimp only
  intro S sub r hr
  have zero (i) (hi : i ∈ S) : r i = 0 := (hr i hi).elim id id
  have h := additive_hit hx μ hμ hP hp he S (outer Q)
    (fun i hi => outer_in_cut (L.child_sub hD (sub hi)))
    (fun i hi j hj ne => outer_apart (L.child_sub hD (sub hi))
      (L.siblings Q hD i (sub hi) j (sub hj) ne))
    (mass x Q) (fun i hi => (L.mean_interval hx hD (sub hi) μ hμ hP hp).2)
    (fun _ hi => L.mass_le hD (sub hi))
  have heq (z : Triple n) : hit S (exits Q z) r = hit S (exits Q z) (fun _ => 0) := by
    unfold hit
    exact congrArg (1 - ·) (prod_congr rfl (fun i hi => zero i (mem_filter.mp hi).1))
  refine le_trans ?_ (le_trans h ?_)
  · refine sum_le_sum fun i hi => ?_
    change m i * payment (p*winner (mass x Q i) p) 0 0 (r i) ≤ m i * (0.978-p*rate (mass x Q i))
    rw [zero _ hi,payment,winner,mul_sub p,mul_div_cancel₀ _ hp0.ne']
    simp
  · exact le_of_eq (congrArg (p * ·) (congrArg q.avg (funext heq).symm))

def apportioned (x : Vec (n+1)) (Q U : Shore (n+1)) (p m : ℝ) :=
  0.178*tau paperPolicy.θ (mass x Q U) - 0.178*(mass x Q U - m) - loss p (slack x Q)*m

theorem winner_child_bound (hD : P.image Fin.castSucc ∈ D)
    (hu : U ∈ L.children (P.image Fin.castSucc))
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P < 1) (hp : 0 < μ.probEvent (InducesTreeOn P))
    (hs : 0 < L.price (P.image Fin.castSucc)) (hr : L.ρ ≤ 0.073)
    (hd : slack x U ≤ 0.284) :
    let Q := P.image Fin.castSucc
    let p := exitMean x μ P
    let m := means (draws P hx μ hp) Q U
    let r := (onRegion μ P hp).avg (fun S => L.full9 S Q U)
    2*L.price Q*apportioned x Q U p m ≤ m*((winner (mass x Q U) p - 1/1000000/p)*r) := by
  let Q := P.image Fin.castSucc
  let m := means (draws P hx μ hp) Q U
  let r := (onRegion μ P hp).avg (fun S => L.full9 S Q U)
  let b := mass x Q U
  have hs' : 0 < L.price Q := hs
  have he2 : excess x P < 2 := by linarith
  have hp3 : exitMean x μ P ≤ 3 := by
    linarith only [he,(attachment_interval hx μ hμ P hP he2).2]
  have h0 : 0 ≤ m := sum_nonneg fun z _ =>
    mul_nonneg ((draws P hx μ hp).nonneg _) (Nat.cast_nonneg _)
  have h1 := (L.mean_interval hx hD hu μ hμ hP hp).2
  have h2 : 0 ≤ r := sum_nonneg fun z _ => mul_nonneg ((onRegion μ P hp).nonneg _)
      (mul_nonneg (by norm_num) (le_max_left _ _))
  have hr0 : 0 ≤ L.ρ := by
    obtain ⟨d,_,_,_,e⟩ := L.checked _ hD U hu
    rw [e]; exact d.extra
  have h3 : 2*L.price Q*(1-b-2*L.ρ*(1-b+(slack x Q+slack x U)/2)) ≤ r := by
    have h : L.repairValue Q U ≤ r := L.repair_mean_lower hx hD hu μ hμ he2 hp
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) h
  have h4 := L.mean9_lower hx hD hu μ hμ hP he2 hp hs hr hd
  have hs0 : 0 ≤ 2*L.price Q := by positivity
  refine winner_child (p_bounds hx μ hμ hP he2).1 hp3 h0 h1 (L.mass_le hD hu)
    (slack_nn hx hP) hs.le h2 ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (width_estimate (L.mass_le hD hu) (slack_nn hx hP) hd hr0 hr) hs0) ?_
  rw [mul_max_of_nonneg _ _ hs0]
  exact max_le h4 h3

end Reservations.Exterior.Trees.RegionList
