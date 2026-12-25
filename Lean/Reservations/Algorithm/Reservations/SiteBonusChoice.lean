import Reservations.SitePairedPrice
import Reservations.SiteRootAssigned
import Reservations.SiteActivation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Fractions of activated credit at the actual incoming cells (§§8,12)

Use the capped table for an unassigned small member with only its mate
incoming, the full table for the other high-site bonuses, and the assigned
column for the chosen low contacts.
-/
namespace Reservations.Sites.Low
set_option maxHeartbeats 480000

theorem lookup_out {j : ℚ} (hj : 0.24 ≤ j) :
    coeff j = 0 ∧ assignedCoeff j = 0 := by
  have hnone : headRows.find? (fun r => decide (j < r.hi)) = none := by
    apply List.find?_eq_none.mpr
    intro r hr
    have hhi : ∀ r ∈ headRows, r.hi ≤ 0.24 := by
      have hh : headRows.all (fun r => decide (r.hi ≤ 0.24)) = true := by decide +kernel
      simpa only [List.all_eq_true, decide_eq_true_eq] using hh
    simp [(le_trans (hhi r hr) hj).not_gt]
  have hl : lookup headRows j = (0,0) := by simp only [lookup,hnone]
  simp only [coeff,assignedCoeff,hl,and_self]

theorem bonus_bounds {j : ℚ} (hj : 0 ≤ j) :
    0 ≤ coeff j ∧ coeff j ≤ 1 ∧ 0 ≤ assignedCoeff j ∧ assignedCoeff j ≤ 1 := by
  by_cases h : j ≤ y
  · obtain ⟨_,hw⟩ := witness f j le_rfl (by decide +kernel) hj h
    exact ⟨hw.fullLo,hw.fullHi,hw.assignedLo,hw.assignedHi⟩
  obtain ⟨hf,ha⟩ := lookup_out ((by decide +kernel : 0.24 ≤ y).trans (le_of_not_ge h))
  rw [hf,ha]; norm_num

end Reservations.Sites.Low

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access
set_option maxHeartbeats 550000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def bonusRate (i : Fin L.m) (U : Piece (n+1)) : ℝ :=
  if highSingle L i then
    if U = smallerEnd L i then
      if upperPair L rx i ∧ highCount L i = 0 then Sites.cappedCoeff (exactSmall L rx i)
      else Sites.Low.coeff (exactSmall L rx i)
    else 0
  else if (L.trial i).z < (k0:ℝ) then
    if U = smallerEnd L i then Sites.Low.assignedCoeff (exactSmall L rx i)
    else Sites.Low.assignedCoeff (exactLarge L rx i)
  else 0

theorem bonusRate_range (i : Fin L.m) (U : Piece (n+1)) :
    bonusRate L rx i U ∈ Set.Icc (0:ℝ) 1 := by
  have hs : 0 ≤ exactSmall L rx i := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_zero,exactSmall_cast]
    exact high_small_nn L i
  have hl : 0 ≤ exactLarge L rx i := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [Rat.cast_zero,exactLarge_cast]
    exact high_large_nn L i
  obtain ⟨h0,h1,h2,h3⟩ := Sites.Low.bonus_bounds hs
  obtain ⟨_,_,h4,h5⟩ := Sites.Low.bonus_bounds hl
  obtain ⟨hc,hd⟩ := Sites.cappedCoeff_bounds (exactSmall L rx i)
  rw [bonusRate,Set.mem_Icc]
  have castRange {z : ℚ} (hz : 0 ≤ z) (hu : z ≤ 1) : 0 ≤ (z:ℝ) ∧ (z:ℝ) ≤ 1 :=
    ⟨Rat.cast_nonneg.mpr hz, by rw [← Rat.cast_one]; exact Rat.cast_le.mpr hu⟩
  split_ifs
  · exact castRange hc hd
  · exact castRange h0 h1
  · exact ⟨le_rfl,zero_le_one⟩
  · exact castRange h2 h3
  · exact castRange h4 h5
  exact ⟨le_rfl,zero_le_one⟩

theorem active_to_gain {r e m p : ℝ} (hr : 0 ≤ r) (hz : 0.24 < e → r = 0)
    (hm : p ≤ m) : activeGain r e p ≤ gain e m r := by
  rw [gain,activeGain]
  split
  · exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right hm _))
      (mul_nonneg (div_nonneg gamma_nn zero_le_two) hr)
  next he => rw [hz (lt_of_not_ge he),mul_zero,zero_mul]

theorem high_rate_vanish {i : Fin L.m} (hi : highSingle L i) (he : 0.24 < smallEx L i) :
    bonusRate L rx i (smallerEnd L i) = 0 := by
  have he' : 0.24 ≤ exactSmall L rx i := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactSmall_cast,show ((0.24:ℚ):ℝ) = 0.24 by norm_num]
    exact he.le
  have hc : Sites.cappedCoeff (exactSmall L rx i) = 0 := by
    rw [Sites.cappedCoeff]
    split_ifs <;> first | rfl | linarith
  rw [bonusRate,ite_eq_left hi,ite_eq_left rfl,hc,(Sites.Low.lookup_out he').1]
  simp only [Rat.cast_zero,ite_self]

variable {L} {t : Fin L.m → ℝ} (p : Fin L.m → ℝ) (q : Fin L.m → Piece (n+1) → ℝ)
  (l w : Fin L.m → ℝ)
local notation "𝒵" => fundedRequests L p q t l w

theorem small_gain_bound (ht : HighDirections L t) (i : Fin L.m) :
    assignedGain L rx i (t i) ≤ gain (Grid.excess x (smallerEnd L i))
      ((𝒵).incoming i (smallerEnd L i) + pairPortion L rx i (smallerEnd L i))
      (bonusRate L rx i (smallerEnd L i)) := by
  have hr := (bonusRate_range L rx i (smallerEnd L i)).1
  rw [endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i)]
  have hn := gain_nn (smallEx L i)
    ((𝒵).incoming i (smallerEnd L i) + pairPortion L rx i (smallerEnd L i)) hr
  by_cases hi : highSingle L i
  · have hv {u v : ℝ} (h : u ≤ v) := active_to_gain (e := smallEx L i) hr (high_rate_vanish L rx hi) h
    have hu : t i ≤ (𝒵).incoming i (smallerEnd L i) := by
      have hy : cutSum x (smallerEnd L i)-2 ≤ (Sites.yPlus:ℝ) :=
        le_trans (high_pair L i hi).small y_le_plus
      rw [incoming,ite_eq_left ⟨hy,.inr ⟨hi,rfl⟩⟩,(high_small_pool p q t l w hi).1]
      exact le_max_right ..
    have hb := (pairPortion_bounds L rx i (smallerEnd L i)).1
    rw [assignedGain]
    by_cases h : upperPair L rx i
    · rw [ite_eq_left h,mateGain]
      by_cases hk : highCount L i = 0
      · rw [ite_eq_left hk]
        have hh := hv (le_add_of_nonneg_left ((𝒵).incoming_bounds i (smallerEnd L i)).1 :
            pairPortion L rx i (smallerEnd L i) ≤ _)
        simpa only [bonusRate,hi,h,hk,ite_true,and_self] using hh
      rw [ite_eq_right hk]
      split
      · have hh := hv (add_le_add hu (le_refl (pairPortion L rx i (smallerEnd L i))))
        simpa only [bonusRate,hi,hk,ite_true,and_false,ite_false] using hh
      exact hn
    rw [ite_eq_right h,highGain]
    split
    · have hh := hv (hu.trans (le_add_of_nonneg_right hb))
      simpa only [bonusRate,hi,h,ite_true,false_and,ite_false] using hh
    exact hn
  have h0 := (ht i).2 hi
  have hh : ¬upperPair L rx i := fun h => hi h.1
  have hφ : 0 ≤ 3+(Column.phi:ℝ) := by norm_num [Column.phi]
  have hx := mul_nonneg hφ (high_small_nn L i)
  rw [assignedGain,ite_eq_right hh,highGain]
  split
  · rw [h0,activeGain,max_eq_left (by linarith only [hx]),mul_zero]
    exact hn
  exact hn

theorem assignedGain_bound (ht : HighDirections L t) (i : Fin L.m) :
    assignedGain L rx i (t i) ≤
      gain (Grid.excess x (L.U i)) ((𝒵).incoming i (L.U i) + pairPortion L rx i (L.U i))
        (bonusRate L rx i (L.U i)) +
      gain (Grid.excess x (L.V i)) ((𝒵).incoming i (L.V i) + pairPortion L rx i (L.V i))
        (bonusRate L rx i (L.V i)) := by
  rw [ends_permute L i (fun U => gain (Grid.excess x U)
    ((𝒵).incoming i U + pairPortion L rx i U) (bonusRate L rx i U))]
  exact (small_gain_bound rx p q l w ht i).trans
    (le_add_of_nonneg_right (gain_nn _ _ (bonusRate_range L rx i _).1))

end Reservations.Assembly
