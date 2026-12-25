import Reservations.SiteNeedyValid
import Reservations.SiteNeedyFunds
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The low-site activation, stopping and ordinary direction terms
-/
namespace Reservations.Sites.Low
set_option maxHeartbeats 2700000
theorem coeff_le_assigned (j : ℚ) : coeff j ≤ assignedCoeff j := by
  have tab : ∀ r ∈ headRows, fullCoeff r ≤ r.assigned := by
    have h : headRows.all (fun r => decide (fullCoeff r ≤ r.assigned)) = true := by decide +kernel
    simpa only [List.all_eq_true,decide_eq_true_eq] using h
  rw [coeff,assignedCoeff,lookup]
  split
  · exact le_rfl
  next r hr => exact tab r (List.mem_of_find?_eq_some hr)
end Reservations.Sites.Low

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount HeadSite.Access
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 1450000
set_option maxRecDepth 3500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {U : Piece (n+1)} {Z : SiteRequests L}
local notation "𝒵" => fundedRequests L p q t l w

def extraAdd (rx : RationalData x) (H : Z.Selection) (a : Fin L.m → ℝ)
    (A : ExtraAttachments L) (i : Fin L.m) (U : Piece (n+1)) :=
  H.enabledAdd (A.far a) (A.en rx) (fun j V => A.inc j V + A.pair rx j V) i U -
    H.lowAt (A.far a) (A.en rx) i U

def extraNet (rx : RationalData x) (H : Z.Selection) (a : Fin L.m → ℝ)
    (A : ExtraAttachments L) (i : Fin L.m) (U : Piece (n+1)) :=
  extraAdd rx H a A i U - lowBonus (bonusRate L rx) Z A.inc (A.pair rx) i U -
    (gamma:ℝ)*A.far a i U - (gamma:ℝ)*(A.inc i U + A.pair rx i U)/2

theorem low_aggregate (H : (𝒵).Selection) (E : H.plan.Placed C)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (a : Fin L.m → ℝ) (A : ExtraAttachments L) (hz : (L.trial i).z < (k0:ℝ)) :
    extraPrice rx H E a A i ≤ residualLow L rx i (q i) +
      extraNet rx H a A i (L.U i) + extraNet rx H a A i (L.V i) := by
  rw [extraPrice,countedSiteCost,enabledNet,lowRefund]
  unfold extraNet extraAdd
  linarith only [low_settlement H E full hq hz,assignedSurplus_nn L rx i,secondSurplus_nn L i]

theorem extra_selected (rx : RationalData x) (H : Z.Selection) (a : Fin L.m → ℝ)
    (A : ExtraAttachments L) (_hu : U ∈ (L.step i).ends) {j : ℚ}
    (hj : cutSum x U - 2 = (j:ℝ)) (h0 : 0 ≤ j) (hy : j ≤ Sites.y) :
    (cQ:ℝ)*chi*phiBill (Grid.excess x U) + extraAdd rx H a A i U +
      (gamma:ℝ)/2*Column.phi*j + stopSaving L U ≤ (Sites.Ss:ℝ)*j := by
  have he := endpoint_excess x U hj (Rat.cast_nonneg.mpr h0)
  have hf := selected_exterior (Rat.cast_nonneg.mpr h0) (Rat.cast_le.mpr hy)
  have hs (m : ℝ) : HeadSite.surcharge (j:ℝ) m ≤ max 0 (HeadSite.halfExtra j) := by
    rw [HeadSite.surcharge]; split; exact le_rfl; exact le_max_left ..
  have hn : (0:ℝ) ≤ chi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ chi)
  have ht := mul_le_mul_of_nonneg_left (HeadT1.restore_half (Rat.cast_nonneg.mpr h0)) gamma_nn
  have hg := mul_nonneg gamma_nn (Rat.cast_nonneg.mpr h0)
  have hh := mul_nonneg hn (le_max_left 0 (HeadSite.halfExtra (j:ℝ)))
  have hb := mul_le_mul_of_nonneg_left
    (hs (Z.incoming i U + (A.inc i U + A.pair rx i U))) hn
  rw [halfExterior,baseExterior] at hf
  rw [extraAdd,enabledAdd,lowAt,stopSaving,he]
  by_cases hr : Fin.last n ∈ U
  · simp only [hr,ite_true,not_true_eq_false,false_and,ite_false]
    split <;> linarith only [hf,hg,hh]
  simp only [hr,not_false_eq_true,true_and,ite_false]
  by_cases ho : H.outgoing i U + A.far a i U = 0 ∧ ¬A.en rx i U
  · have h : ¬(A.en rx i U ∨ H.outgoing i U + A.far a i U ≠ 0) :=
      not_or.mpr ⟨ho.2,not_not.mpr ho.1⟩
    rw [ite_eq_left ho,ite_eq_right (fun h' => h h'.2)]
    split <;> linarith only [hf,hg,hb]
  have h : A.en rx i U ∨ H.outgoing i U + A.far a i U ≠ 0 := by tauto
  simp only [h,ho,and_true,ite_false]
  split <;> linarith only [ht,hf,hb]

theorem low_activation (_H : Z.Selection) (A : ExtraAttachments L) (rx : RationalData x)
    {j α : ℚ} (hj : cutSum x U - 2 = (j:ℝ)) (h0 : 0 ≤ j) (_hy : j ≤ Sites.y)
    (hr : bonusRate L rx i U = (Sites.Low.assignedCoeff j:ℝ))
    (ha : 0 ≤ α) (hb : α ≤ Sites.Low.assignedCoeff j)
    (target : ℚ) {v s : ℝ}
    (hv : v ≤ Z.incoming i U + A.inc i U + A.pair rx i U)
    (ht : (target:ℝ) - v ≤ s) (hs : 0 ≤ s) :
    (Sites.bonus α j target:ℝ) ≤ (gamma:ℝ)/2*Column.phi*j +
      lowBonus (bonusRate L rx) Z A.inc (A.pair rx) i U + (gamma:ℝ)*s/2 := by
  have he := endpoint_excess x U hj (Rat.cast_nonneg.mpr h0)
  have hα := (Sites.Low.bonus_bounds h0).2.2.2
  have hr' : ∀ e : ℝ, activeGain (α:ℝ) j e ≤ activeGain (Sites.Low.assignedCoeff j:ℝ) j e := by
    intro e
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Rat.cast_le.mpr hb) (div_nonneg gamma_nn zero_le_two)) (le_max_left ..)
  have ht' : (target:ℝ) - s ≤ Z.incoming i U + A.inc i U + A.pair rx i U :=
    by linarith only [ht,hv]
  have hp : activeGain (α:ℝ) j ((target:ℝ)-s) ≤
      lowBonus (bonusRate L rx) Z A.inc (A.pair rx) i U := by
    rw [lowBonus,he,hr]
    refine (hr' _).trans (active_to_gain (Rat.cast_nonneg.mpr (ha.trans hb)) ?_ ht')
    intro h
    have hj' : 0.24 ≤ j := by
      apply (Rat.cast_le (K := ℝ)).mp
      rw [show ((0.24:ℚ):ℝ) = 0.24 by norm_num]; exact h.le
    rw [(Sites.Low.lookup_out hj').2,Rat.cast_zero]
  have shift := gain_shift (e := (j:ℝ)) (Rat.cast_nonneg.mpr ha)
    (Rat.cast_le.mpr (hb.trans hα)) (sub_le_self (target:ℝ) hs)
  simp only [Sites.bonus,Sites.posPart,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,
    Rat.cast_max,Rat.cast_zero,show ((3:ℚ):ℝ) = 3 by norm_num,
    show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.φ = Column.phi from rfl,
    show Sites.γ = gamma from rfl]
  unfold activeGain at shift hp
  linarith only [shift,hp]
end Reservations.Assembly
