import Reservations.ProposalTodayAssignedPrice
import Reservations.ProposalTodayObstruction
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Mixing and leak costs for the assigned §8 table

For an assigned member, the actual fraction is the table coefficient
divided by the assignment multiplier. The added charge is paid once
on the excluded witness mass. The target credit uses this very same
fraction and the original incoming shortfall.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor
open Column Assigned
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

def guaranteed (e u T l t : ℝ) : ℝ :=
  min (max (t * factorI e u T) (t * priceI e u T (correction e) - Real.exp (-1)*l))
      (max (t * factorY e u T) (t * priceY e u T - Real.exp (-1)*l))

theorem Kpos : 0 < (K:ℝ) := by norm_num [K]
theorem leak_bound : (K:ℝ)*Real.exp (-1) ≤ 1.26 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  norm_num [K]
  linarith only [Real.exp_one_gt_d9]

variable {e u T t L l b r p I H : ℝ} {j : ℚ}

theorem full_pay (ht : 0 ≤ t)
    (h : b ≤ (K:ℝ) * min (factorI e u T) (factorY e u T)) :
    b*t ≤ (K:ℝ)*guaranteed e u T L t := by
  have hm : t * min (factorI e u T) (factorY e u T) ≤ guaranteed e u T L t := by
    exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) ht).trans (le_max_left _ _))
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) ht).trans (le_max_left _ _))
  linarith only [mul_le_mul_of_nonneg_right h ht,mul_le_mul_of_nonneg_left hm Kpos.le]

theorem assigned_pay (ht : 0 ≤ t) (hL : 0 ≤ L) (h : r ≤ (K:ℝ)*score e u T) :
    r*t ≤ (K:ℝ)*guaranteed e u T L t + 1.26*L := by
  have hm : t * score e u T - Real.exp (-1)*L ≤ guaranteed e u T L t := by
    exact le_min ((sub_le_sub (mul_le_mul_of_nonneg_left (min_le_left _ _) ht) le_rfl).trans
          (le_max_right _ _))
      ((sub_le_sub (mul_le_mul_of_nonneg_left (min_le_right _ _) ht) le_rfl).trans
          (le_max_right _ _))
  linarith only [mul_le_mul_of_nonneg_right h ht,mul_le_mul_of_nonneg_left hm Kpos.le,
    mul_le_mul_of_nonneg_right leak_bound hL]

theorem low_credit (h0 : 0 ≤ b) (h1 : b ≤ 1) :
    b*max 0 (H-p*e) ≤ b*max 0 (I-p*e) + max 0 (H-I) := by
  have hh : max 0 (H-p*e) ≤ max 0 (I-p*e) + max 0 (H-I) :=
    max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (by linarith only [le_max_right (0:ℝ) (I-p*e),le_max_right (0:ℝ) (H-I)])
  linarith only [mul_le_mul_of_nonneg_left hh h0,mul_le_of_le_one_left
    (le_max_left (0:ℝ) (H-I)) h1]

theorem extra_credit (hn : 0 ≤ l) (hs : l ≤ e) (he : e ≤ 0.24)
    (hp : 3.5 ≤ p) (hH : H ≤ 0.845) (hi : 2*u+e ≤ I) (hm : 1 < mult l u) :
    mult l u * max 0 (H-p*e) ≤ max 0 (I-p*e) := by
  have hd : 0 < den l := by unfold den;linarith
  have cap : H-p*e ≤ den l := by
    unfold den
    linarith only [hs,hH,mul_le_mul_of_nonneg_right hp (hn.trans hs)]
  have equation : (mult l u-1)*den l = 2*u+l-0.845 := by
    have h : 1 < (2*u-2.5*l)/den l := (lt_max_iff.mp hm).resolve_left (lt_irrefl _)
    rw [mult,max_eq_right h.le,sub_mul,div_mul_cancel₀ _ hd.ne']
    unfold den
    ring
  rcases le_or_gt (H-p*e) 0 with h|h
  · rw [max_eq_left h,mul_zero]
    exact le_max_left _ _
  rw [max_eq_right h.le]
  refine le_trans ?_ (le_max_right _ _)
  linarith only [mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr hm.le),equation,hi,hH,hs]

theorem bounds (hj : 0 ≤ j) (he : j < 0.24) :
    (0 ≤ (Sites.Low.coeff j : ℝ) ∧ (Sites.Low.coeff j : ℝ) ≤ 1) ∧
    (0 ≤ (Sites.Low.assignedCoeff j : ℝ) ∧ (Sites.Low.assignedCoeff j : ℝ) ≤ 1) := by
  obtain ⟨z,hz,_,_,_,eq⟩ := Sites.Low.lookupHit Sites.headRows 0 j Sites.Low.complete hj he
  have h := of_decide_eq_true (List.all_eq_true.mp Sites.Low.cuts z hz)
  rw [Sites.Low.coeff,Sites.Low.assignedCoeff,eq]
  exact ⟨⟨Rat.cast_nonneg.mpr h.1, (Rat.cast_le.mpr h.2.1).trans_eq Rat.cast_one⟩,
    Rat.cast_nonneg.mpr h.2.2.1,(Rat.cast_le.mpr h.2.2.2.1).trans_eq Rat.cast_one⟩

def Paid (e u T L t b cost r : ℝ) :=
  0 ≤ r ∧ r ≤ b ∧ b ≤ 1 ∧ r*t ≤ (K:ℝ)*guaranteed e u T L t + cost

theorem assigned_receipt (hj : 0 ≤ j) (he : j < 0.24) (hu : (j:ℝ) < u)
    (hi : u ≤ 1/2) (hT : 0 ≤ T) (hl : T < u-j) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    ∃ r : ℝ, Paid j u T L t (Sites.Low.assignedCoeff j) (1.26*L) r ∧
      ∀ I H p : ℝ, 2*u+j ≤ I → H ≤ 0.845 → 3.5 ≤ p →
        (Sites.Low.assignedCoeff j:ℝ)*max 0 (H-p*j) ≤ r*max 0 (I-p*j) + max 0 (H-I) := by
  obtain ⟨l,h0,h1,h2⟩ := assigned_price hj he hu hi hT hl
  obtain ⟨hb,hb'⟩ := (bounds hj he).2
  let b := (Sites.Low.assignedCoeff j:ℝ)
  have lo : 1 ≤ mult l u := le_max_left _ _
  have hm := zero_lt_one.trans_le lo
  refine ⟨b/mult l u,⟨div_nonneg hb hm.le,div_le_self hb lo,hb',
    assigned_pay ht hL ((div_le_iff₀ hm).mpr h2)⟩,?_⟩
  intro I H p hI hH hp
  rcases lo.eq_or_lt with h|h
  · rw [← h,div_one]
    exact low_credit hb hb'
  have hu' : (j:ℝ) ≤ 0.24 := ((Rat.cast_le (K:=ℝ)).mpr he.le).trans_eq (by norm_num)
  have h' := extra_credit h0 h1 hu' hp hH hI h
  have h'' := mul_le_mul_of_nonneg_left h' (div_nonneg hb hm.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hm.ne'] at h''
  exact h''.trans (le_add_of_nonneg_right (le_max_left _ _))

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Exterior.Proposals.Small.Survivor.assigned_receipt
