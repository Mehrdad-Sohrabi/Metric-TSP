import Reservations.SiteOrdinaryPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Low assigned-member incomes on the physical contacts (§12)

Every assignment earns the fixed credit A_z. At a selected member the
reverse direction is present and the head target has already set aside
half the shortfall. Mixed partners also use the reverse direction.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def lowShortfall (i : Fin L.m) (U : Piece (n+1)) (p : ℝ) : ℝ :=
  if (L.localPlan (L.site i)).hasLow (L.step i) U ∧ cutSum x U - 2 ≤ (y:ℝ)
  then (gamma:ℝ)*(1-(L.trial i).z-p)/2 else 0

def lowFixed (i : Fin L.m) (U : Piece (n+1)) : ℝ :=
  if (L.localPlan (L.site i)).hasLow (L.step i) U then Sites.chosen (exactRate L rx i) else 0

def lowBase (i : Fin L.m) (U : Piece (n+1)) (p : ℝ) : ℝ :=
  (L.localPlan (L.site i)).baseLow (L.step i) U (smallAssigned L i) (lowMixed L rx i) +
    lowFixed L rx i U + lowShortfall L i U p

theorem mixed_bound {i : Fin L.m} (hm : lowMixed L rx i = true) :
    largeEx L i ≤ (Sites.yPlus:ℝ) := by
  have he : exactLarge L rx i ≤ Sites.yPlus := by
    rw [lowMixed,Sites.Low.isMixed] at hm
    split at hm
    · exact of_decide_eq_true hm
    exact le_trans (of_decide_eq_true hm) (by decide +kernel : Sites.y+0.025 ≤ Sites.yPlus)
  exact (exactLarge_cast L rx i).symm.trans_le (Rat.cast_le.mpr he)

theorem excess_le_large {i : Fin L.m} {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    cutSum x U - 2 ≤ largeEx L i := by
  rcases mem_insert.mp hu with h|h
  · rw [h,largeEx]
    exact le_max_left _ _
  rw [mem_singleton.mp h,largeEx]
  exact le_max_right _ _

theorem low_fixed_at {i : Fin L.m} {U : Piece (n+1)} {p : ℝ}
    (full : (L.localPlan (L.site i)).Full) (hz : (L.trial i).z < (k0:ℝ))
    (hp : (L.localPlan (L.site i)).LowDirection (L.step i) U p) :
    lowFixed L rx i U ≤ (Sites.σ:ℝ)*p ∧ 0 ≤ p ∧ p ≤ 1-(L.trial i).z := by
  let Q := L.localPlan (L.site i)
  have hz1 := rate_ceiling L i
  rcases hp with ⟨hp,he⟩|⟨V,hv,hp,ht,_⟩
  · have hw : Q.hasLow (L.step i) U = false := by simp [hasLow,Q,he]
    rw [lowFixed,ite_eq_right (show ¬ Q.hasLow (L.step i) U = true by simp [hw]),hp,mul_zero]
    exact ⟨le_rfl,le_rfl,sub_nonneg.mpr hz1⟩
  have hw : Q.hasLow (L.step i) U = true := decide_eq_true ⟨V,hv⟩
  obtain ⟨_,⟨hm,hr,_⟩,hcost⟩ := Q.low_assigned hx full (L.in_plan i) hz hv
  have hn := Q.time_nn hx (mem_filter.mp hm).1 (L.in_plan i)
  have hstar : (0:ℝ) ≤ Sites.aStar := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.aStar)
  refine ⟨?_,hstar.trans ht.le,?_⟩
  · rw [lowFixed,ite_eq_left hw,Sites.chosen,Rat.cast_mul,Rat.cast_sub,Rat.cast_sub,
      Rat.cast_one,Rat.cast_mul,exactRate_cast]
    apply mul_le_mul_of_nonneg_left _ sigma_nn
    rw [hp]
    exact sub_le_sub_left ((le_of_lt (by linarith only [hr,hcost] :
      Q.time V (L.step i).live < (scQ:ℝ)*((L.step i).trial x).z))) _
  rw [hp]
  exact sub_le_self _ hn

variable {L rx} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

theorem low_pool_eq (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t l w : Fin L.m → ℝ) {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ)) (U : Piece (n+1)) :
    (fundedRequests L p q t l w).pool i U = q i U := by
  have hh : ¬ highSingle L i := fun h => hz.not_ge (Incidence.paperPolicy.ordered'.trans h.1)
  simp [fundedRequests,withLargePool,allContactPool,contactPool,hh,hz]

theorem low_incoming (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
    (t l w : Fin L.m → ℝ) {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ))
    {U : Piece (n+1)} (hy : cutSum x U - 2 ≤ (Sites.yPlus:ℝ)) :
    q i U ≤ (fundedRequests L p q t l w).incoming i U := by
  rw [incoming,ite_eq_left ⟨hy,.inl hz⟩,low_pool_eq _ _ _ _ _ hz]
  exact le_max_right ..

theorem low_gross_paid (p t l w : Fin L.m → ℝ)
    (hq : LowDirections L rx q) {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ))
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    (L.localPlan (L.site i)).grossLow (L.step i) U (lowMixed L rx i) (q i U) +
      lowShortfall L i U (q i U) ≤
        (gamma:ℝ)*(q i U) + (gamma:ℝ)/2*(fundedRequests L p q t l w).incoming i U := by
  have hpos := mul_nonneg gamma_nn ((fundedRequests L p q t l w).incoming_bounds i U).1
  let Q := L.localPlan (L.site i)
  by_cases ha : Q.hasLow (L.step i) U = true
  · rw [lowShortfall,grossLow,ite_eq_left ha]
    by_cases he : cutSum x U - 2 ≤ (y:ℝ)
    · rw [ite_eq_left he,ite_eq_left ⟨ha,he⟩]
      have h := mul_le_mul_of_nonneg_left (low_incoming p q t l w hz (he.trans y_le_plus)) gamma_nn
      change 3*(gamma:ℝ)*q i U/2 - (gamma:ℝ)*(1-(L.trial i).z-q i U)/2 + _ ≤ _
      linarith only [h]
    rw [ite_eq_right (fun h => he h.2 : ¬ (Q.hasLow (L.step i) U = true ∧ _)),ite_eq_right he]
    split
    next hm =>
      have hy := (excess_le_large L hu).trans (mixed_bound L rx hm)
      linarith only [mul_le_mul_of_nonneg_left (low_incoming p q t l w hz hy) gamma_nn]
    linarith only [hpos]
  have h0 : q i U = 0 := by
    rcases ((hq i).2 hz).1 U hu with h|⟨v,hv,_⟩
    · exact h.1
    exact (ha (decide_eq_true ⟨v,hv⟩)).elim
  have hx0 : ¬ ((L.localPlan (L.site i)).hasLow (L.step i) U = true ∧ cutSum x U - 2 ≤ (y:ℝ)) := fun h => ha h.1
  rw [grossLow,ite_eq_right ha,lowShortfall,ite_eq_right hx0,h0]
  linarith only [hpos]

end Reservations.Assembly
