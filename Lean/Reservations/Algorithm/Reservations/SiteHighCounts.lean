import Reservations.SiteHighTargets

/-! # Shortfall of the small member's chosen contact, (pair:highmargin)
For one or two assignments keep γt/2 for the bonus shortfall.
For at least three assignments the capacity inequality pays the
third entry, using its monotonicity in the count and excess.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Bands.Region.Schedule
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

theorem small_price_facts :
    0 ≤ (Sites.c:ℝ) ∧ 0 ≤ (Sites.U:ℝ) ∧ 0 ≤ (Sites.r:ℝ) ∧
    0 ≤ (cQ:ℝ) ∧ (Sites.r:ℝ)+(gamma:ℝ)/2 ≤ (cQ:ℝ) ∧
    (Sites.c:ℝ) ≤ (Sites.T:ℝ) ∧
    (Sites.T:ℝ) ≤ (cQ:ℝ)-(Sites.r:ℝ)/3 ∧
    (cQ:ℝ)*oddsQ*Incidence.paperPolicy.κ₀ = (Sites.c:ℝ)*Sites.U := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.c)
  · exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.U)
  · exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.r)
  · exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ)
  · exact_mod_cast (by decide +kernel : Sites.r+gamma/2 ≤ cQ)
  · exact_mod_cast (by decide +kernel : Sites.c ≤ Sites.T)
  · exact_mod_cast (by decide +kernel : Sites.T ≤ cQ-Sites.r/3)
  · have he : (Sites.q:ℝ) = oddsQ := by
      change ((Column.theta/(1-Column.theta):ℚ):ℝ) = (Column.theta:ℝ)/(1-(Column.theta:ℝ))
      push_cast
      rfl
    rw [← he]
    change (cQ:ℝ)*Sites.q*(k0:ℝ) = _
    exact_mod_cast (by decide +kernel : cQ*Sites.q*k0 = Sites.c*Sites.U)

theorem small_one_two {k : ℕ} {p t I : ℝ}
    (hk : 1 ≤ k) (ht : k ≤ 2) (hn : 0 ≤ t)
    (hmin : (k:ℝ)*((Sites.U:ℝ)-p) ≤ t)
    (hcost : (cQ:ℝ)*I + (cQ:ℝ)*t ≤ (Sites.c:ℝ)*k*Sites.U) :
    (Sites.r:ℝ)*Sites.U - 2*(Sites.c:ℝ)*Sites.U + (cQ:ℝ)*I ≤
      (Sites.r:ℝ)*p - (gamma:ℝ)*((Sites.U:ℝ)-p)/2 -
        (if k = 1 then (Sites.c:ℝ)*Sites.U else 0) := by
  obtain ⟨_,_,hr,_,hQ,_,_,_⟩ := small_price_facts
  have hg : (0:ℝ) ≤ gamma := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ gamma)
  have hl : (Sites.U:ℝ)-p ≤ t := by
    interval_cases k <;> norm_num at hmin <;> linarith only [hn,hmin]
  have hh := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ (Sites.r:ℝ)+(gamma:ℝ)/2 by linarith only [hr,hg])
  have hp := mul_le_mul_of_nonneg_right hQ hn
  interval_cases k <;> norm_num only [Nat.cast_one,Nat.cast_ofNat,ite_true,ite_false,
    show ¬(2:ℕ) = 1 by decide] at hcost ⊢ <;> linarith only [hh,hp,hcost]

theorem small_three {k : ℕ} {p t I j M : ℝ}
    (hk : 3 ≤ k) (hn : 0 ≤ t) (hj : j ≤ (y:ℝ))
    (hmin : (k:ℝ)*((Sites.U:ℝ)-p) ≤ t)
    (hcap : (k:ℝ)*Sites.U - (M+j) ≤ t)
    (hcost : (cQ:ℝ)*I + (cQ:ℝ)*t ≤ (Sites.c:ℝ)*k*Sites.U) :
    (Sites.r:ℝ)*Sites.U + ((cQ:ℝ)-(Sites.r:ℝ)/3-Sites.c)*(3*(Sites.U:ℝ)-M-y) +
      ((Sites.T:ℝ)-Sites.c)*y + (cQ:ℝ)*I ≤
      (Sites.r:ℝ)*p + (Sites.c:ℝ)*M + (Sites.T:ℝ)*j := by
  obtain ⟨hc0,hu,hr,_,_,hc,hT,_⟩ := small_price_facts
  have hk' : (3:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have hsmall : 3*((Sites.U:ℝ)-p) ≤ t := by
    rcases le_total 0 ((Sites.U:ℝ)-p) with h|h
    · exact (mul_le_mul_of_nonneg_right hk' h).trans hmin
    linarith only [hn,h]
  have hh := mul_le_mul_of_nonneg_left hsmall hr
  have he := mul_le_mul_of_nonneg_left hcap (hc0.trans (hc.trans hT))
  have hj' := mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr hT)
  have hk'' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk' hu)
    (sub_nonneg.mpr (hc.trans hT))
  linarith only [hh,he,hj',hk'',hcost]

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def highPrior (i : Fin L.m) := (L.localPlan (L.site i)).highTime (L.step i) (largerEnd L i)
def HighOfferAt (i : Fin L.m) (p : ℝ) :=
  (L.localPlan (L.site i)).SmallOffer (L.step i) (smallerEnd L i) (largerEnd L i) p

theorem high_count_facts (i : Fin L.m) (h : highSingle L i) (full : (L.localPlan (L.site i)).Full)
    {p : ℝ} (hp : HighOfferAt L i p) :
    0 ≤ highPrior L i ∧
    (highCount L i:ℝ)*((Sites.U:ℝ)-p) ≤ highPrior L i ∧
    (highCount L i:ℝ)*Sites.U - ((highM L rx i:ℝ)+smallEx L i) ≤ highPrior L i ∧
    (cQ:ℝ)*highSmallInc L i + (cQ:ℝ)*highPrior L i ≤ (Sites.c:ℝ)*highCount L i*Sites.U := by
  have hs := L.in_plan i
  let q := L.localPlan (L.site i)
  obtain ⟨a,b⟩ := q.high_time_bounds hx full hs (high_pair L i h)
  have hu : (Sites.U:ℝ) = 1-Incidence.paperPolicy.κ₀ := by
    change ((1-k0:ℚ):ℝ) = 1-(k0:ℝ)
    push_cast
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · refine sum_nonneg fun v hv => ?_
    exact q.prior_nonneg hx hs (q.highAssigned_mem hv).1 _
  · rw [hu]
    exact q.high_offer_time hp
  · rw [hu,highM_cast,← (smallerEnd_spec L i).2]
    exact b
  · obtain ⟨_,_,_,hQ,_,_,_,he⟩ := small_price_facts
    rw [← mul_add]
    refine (mul_le_mul_of_nonneg_left a hQ).trans_eq ?_
    rw [highCount,show ∀ k : ℝ, (Sites.c:ℝ)*k*Sites.U = k*((Sites.c:ℝ)*Sites.U)
      from fun k => by ring,← he]
    dsimp only [q]
    ring

end Reservations.Assembly
