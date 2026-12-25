import Reservations.ChildTolls

/-!
# The two leftovers of the nonmixed head row

`paper_fits` leaves two terms that the head allowance at remaining children does not pay.

* `removedPhi`: the regional price `Φ(e_R)` of a region whose own set is removed. In the draft
  this is part of the site cost `V_i^h` (Proposition `head:sum`, Draft line 3704: "count the two
  removed members' regional exterior prices"), which Proposition `pair:payment` (lines 4054–4073)
  bounds against the removal budget `𝒟(κ_i, E_i)`. Its margin checks (lines 4773–5723) charge a
  removed member of excess `e` at most `c_Q χ (e + min(e,2))` in site units ("by the nonmixed
  estimate", lines 5676–5680). In Lean the site cost is `headSites` in `LinkBounds.Bounds.pay`, whose
  right side `atSites L (allowance L)` is `𝒟` (the score `w(z) − d_s E/2` and its payment
  `P_* a₊ − 24.55 a₋`). `removedPhi_le` proves the draft's per-member charge in Lean: the
  leftover is at most `χ ∑ arrival(U) (e_U + min(e_U, 2))` over removed members, in their site
  units. That it is paid is the content of `pair:payment`, which is not formalized.
* `smallPart`: the deductions `d⁺ ≤ s₀ min(e, e_*)/2` at candidate children (`smallPart_le`),
  paid in the draft by the unused continuation in Lemma `head:joint` (line 3271).
  `smallPart_arrival` writes their total at the candidates' own arrival prices.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Controls.Region
open scoped Classical
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- **The nonmixed estimate of the draft** (lines 5676–5680): `Φ(e) ≤ e + min(e, 2)`, that is
`Φ(e) ≤ 2e` through `e = 2` and `Φ(e) = 2 + e` above. -/
theorem phiBill_le_double {e : ℝ} (he : 0 ≤ e) : phiBill e ≤ e + min e 2 := by
  have hphi : φ ≤ 2 := by norm_num [φ]
  have hphi0 : 0 ≤ φ := by norm_num [φ]
  have hs0 : 0 ≤ s0 := by norm_num [s0,φ]
  -- the curved price is at most `2e` whenever the rate `r` satisfies `4 + e ≤ r(2 + (1-φ)e)`
  have curved : ∀ r : ℝ, e < 2 → 4 + e ≤ r*(2+(1-φ)*e) →
      Exterior.Score.regionPrice r e φ ≤ 2*e := by
    intro r h2 hr
    unfold Exterior.Score.regionPrice Exterior.Score.scale
    have h4 : 0 < 4 + e := by linarith
    have h2e : 0 < 2 - e := by linarith
    rw [show 2 + e - r*(2-e)/(4+e)*(2+(1-φ)*e) = 2 + e - (2-e)*(r*(2+(1-φ)*e))/(4+e) by ring]
    have : (2-e)*(4+e) ≤ (2-e)*(r*(2+(1-φ)*e)) := mul_le_mul_of_nonneg_left hr h2e.le
    have hdiv : 2 - e ≤ (2-e)*(r*(2+(1-φ)*e))/(4+e) := by
      rw [le_div_iff₀ h4]
      linarith
    linarith
  have rate : ∀ r : ℝ, (Column.rB:ℝ) ≤ r → 4 + e ≤ r*(2+(1-φ)*e) := by
    intro r hr
    have h1φ : (0:ℝ) ≤ 1 - φ := by norm_num [φ]
    have hf : 0 ≤ 2+(1-φ)*e := by nlinarith [mul_nonneg h1φ he]
    have h1 : (Column.rB:ℝ)*(2+(1-φ)*e) ≤ r*(2+(1-φ)*e) := mul_le_mul_of_nonneg_right hr hf
    have h2 : 4 + e ≤ (Column.rB:ℝ)*(2+(1-φ)*e) := by
      norm_num [Column.rB,φ]
      nlinarith
    linarith
  have hmin : e < 2 → min e 2 = e := fun h => min_eq_left h.le
  unfold phiBill
  split_ifs with h1 h2 h3 h4
  · -- e ≤ 0.020
    unfold earlyPrice
    rw [hmin (by linarith)]
    have : 0 ≤ s0*min e (Column.y0:ℝ) := mul_nonneg hs0 (le_min he (by norm_num [Column.y0]))
    nlinarith
  · rw [hmin (by norm_num [Column.y] at h2; linarith)]
    nlinarith
  · rw [hmin (by linarith)]
    refine max_le (by nlinarith) ?_
    have := curved (Column.rH:ℝ) (by linarith) (rate _ (by norm_num [Column.rH,Column.rB]))
    linarith
  · rw [hmin h4]
    refine max_le (by nlinarith) ?_
    have hlate : (Column.rB:ℝ) ≤ lateRate e := by
      unfold lateRate thirdFactor
      have hcr : (1:ℝ) ≤ cr .high/cr .low := by
        rw [le_div_iff₀ (by norm_num [cr])]
        norm_num [cr]
      have hfac : 1 ≤ (cr .high/cr .low)*(2-e)+e-1 := by nlinarith
      have hrb : (0:ℝ) ≤ (Column.rB:ℝ) := by norm_num [Column.rB]
      nlinarith
    have := curved (lateRate e) h4 (rate _ hlate)
    linarith
  · rw [min_eq_right (by linarith)]
    linarith

/-- The price of a region is at most `χ` times the arrival price of its own set. -/
theorem region_price_le (hc : IsMetric c) (R : Region d) (hu : R.P ≠ univ) :
    R.price ≤ (Column.chi:ℝ)*Grid.arrival hc d.u R.P := by
  obtain ⟨hm,hb⟩ := Grid.region_birth hc R hu
  have hs := Grid.shift_ok d
  obtain ⟨_,_,hsk,_⟩ := Grid.prices_nn hc hs hm
  have hbp := Grid.birth_price hc hs hm
  have hchi : (0:ℝ) ≤ 1-(Column.chi:ℝ) := by norm_num [Column.chi,Column.mu,Column.rho]
  rw [← hb,hbp]
  nlinarith [mul_nonneg hchi hsk]

/-- **The removed regions' leftover in the draft's site units.** The regional prices not paid at
remaining children are at most `χ (e + min(e,2))` per removed member, at its arrival price: the
charge `c_Q χ [E + min(E,2)]` of the draft's `pair:payment` checks, after multiplying by `c_Q`. -/
theorem removedPhi_le (hc : IsMetric c) :
    ∑ R : Region d, H.removedPhi R ≤
      (Column.chi:ℝ)*∑ U ∈ Grid.members c ∩ H.removals,
        Grid.arrival hc d.u U*(Grid.excess x U + min (Grid.excess x U) 2) := by
  classical
  set A := (univ : Finset (Region d)).filter fun R => R.P ∈ H.removals ∧ R.P ≠ univ
  have hchi : (0:ℝ) ≤ (Column.chi:ℝ) := by norm_num [Column.chi,Column.mu,Column.rho]
  have hsplit : ∑ R : Region d, H.removedPhi R =
      ∑ R ∈ A, R.price*phiBill (Grid.excess x R.P) := by
    rw [sum_filter]
    refine sum_congr rfl fun R _ => ?_
    unfold removedPhi
    by_cases hu : R.P = univ
    · have h0 : Grid.excess x R.P = 0 := by rw [Grid.excess,ite_eq_left hu]
      have hz : phiBill (Grid.excess x univ) = 0 := by rw [← hu,h0,phiBill_at_zero]
      simp only [hu,or_true,ite_true,ne_eq,not_true_eq_false,and_false,ite_false]
      rw [hz,mul_zero]
    · by_cases hr : R.P ∈ H.removals
      · simp [hr,hu]
      · simp [hr,hu]
  rw [hsplit]
  have hterm : ∀ R ∈ A, R.price*phiBill (Grid.excess x R.P) ≤
      (Column.chi:ℝ)*(Grid.arrival hc d.u R.P*
        (Grid.excess x R.P + min (Grid.excess x R.P) 2)) := by
    intro R hR
    obtain ⟨-,hu⟩ := (mem_filter.mp hR).2
    obtain ⟨hm,_⟩ := Grid.region_birth hc R hu
    have h0 := Grid.excess_nn hx hm
    have hp := region_price_le hc R hu
    have hb := phiBill_le_double h0
    have hbn := bill_nn h0
    have hpos : 0 ≤ R.price := (d.positive _).le
    have ha := (Grid.prices_nn hc (Grid.shift_ok d) hm).1
    calc R.price*phiBill (Grid.excess x R.P)
        ≤ ((Column.chi:ℝ)*Grid.arrival hc d.u R.P)*phiBill (Grid.excess x R.P) :=
          mul_le_mul_of_nonneg_right hp hbn
      _ ≤ ((Column.chi:ℝ)*Grid.arrival hc d.u R.P)*
            (Grid.excess x R.P + min (Grid.excess x R.P) 2) :=
          mul_le_mul_of_nonneg_left hb (mul_nonneg hchi ha)
      _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hchi
  rw [← sum_image (f := fun U => Grid.arrival hc d.u U*(Grid.excess x U + min (Grid.excess x U) 2))
    (fun R _ R' _ h => Region.P_injective h)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro U hU
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hU
    obtain ⟨hr,hu⟩ := (mem_filter.mp hR).2
    exact mem_inter.mpr ⟨(Grid.region_birth hc R hu).1,hr⟩
  · intro U hU _
    have hm := (mem_inter.mp hU).1
    have h0 := Grid.excess_nn hx hm
    exact mul_nonneg (Grid.prices_nn hc (Grid.shift_ok d) hm).1
      (add_nonneg h0 (le_min h0 (by norm_num)))

/-- The small deductions, at the candidates' own arrival prices: their total is
`∑ s₀-weighted min(e_U, e_*)/2` over candidate children, each counted once. -/
theorem smallPart_arrival (hc : IsMetric c) :
    ∑ R : Region d, R.price*H.smallPart R ≤
      s0/2*∑ U ∈ (univ.filter fun R : Region d => eligibleRegion R).biUnion
        (fun R => (H.localPlan R).candidates),
        Grid.arrival hc d.u U*min (Grid.excess x U) (Column.fixed:ℝ) := by
  classical
  set E := (univ : Finset (Region d)).filter fun R => eligibleRegion R
  have hdisj : (E : Set (Region d)).PairwiseDisjoint fun R => (H.localPlan R).candidates := by
    intro R _ R' _ hne
    refine disjoint_left.mpr fun U h h' => hne ?_
    exact Grid.child_unique (H.candidate_child R h) (H.candidate_child R' h')
  rw [sum_biUnion hdisj,mul_sum]
  have h1 : ∑ R : Region d, R.price*H.smallPart R =
      ∑ R ∈ E, R.price*∑ U ∈ (H.localPlan R).candidates,
        min s0 (2.5*(1-R.outer U))*min (Grid.excess x U) (Column.fixed:ℝ)/2 := by
    rw [sum_filter]
    refine sum_congr rfl fun R _ => ?_
    unfold smallPart
    split_ifs <;> simp
  rw [h1]
  refine sum_le_sum fun R _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun U hU => ?_
  have harr := (Grid.child_info hc R (H.candidate_child R hU)).2
  rw [harr]
  have hpos : 0 ≤ R.price := (d.positive _).le
  have hm := (Grid.child_info hc R (H.candidate_child R hU)).1
  have h0 := Grid.excess_nn hx hm
  have hmn : 0 ≤ min (Grid.excess x U) (Column.fixed:ℝ) := le_min h0 (by norm_num [Column.fixed])
  have hle : min s0 (2.5*(1-R.outer U)) ≤ s0 := min_le_left _ _
  have := mul_le_mul_of_nonneg_right hle hmn
  have := mul_le_mul_of_nonneg_left this hpos
  nlinarith

end Reservations.Bands.Schedules
