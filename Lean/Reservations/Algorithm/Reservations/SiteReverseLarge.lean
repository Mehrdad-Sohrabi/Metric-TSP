import Reservations.SiteReverseSmall
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The assigned large member at low rates. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount HeadSite.Access
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 1700000
set_option maxRecDepth 4300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {U : Piece (n+1)} {Z : SiteRequests L}
local notation "𝒵" => fundedRequests L p q t l w


def wideSurcharge (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m) :=
  if lowMixed L rx i = false ∧ largeEx L i ≤ (Sites.yPlus:ℝ)
  then (chi:ℝ)*max 0 (HeadSite.halfExtra (largeEx L i)) else 0

theorem reverse_base (rx : RationalData x) (h : soleReverse L i) (b : ℝ) :
    (Sites.Pb (exactRate L rx i) (exactLarge L rx i):ℝ) +
      ((if Sites.Low.isMixed false (exactLarge L rx i) then Sites.γ/5 else 0:ℚ):ℝ) ≤
        lowBase L rx i (largerEnd L i) b := by
  have hv := (largerEnd_spec L i).2
  have he := not_le.mpr (hv.symm ▸ h.2.1 : (y:ℝ) < cutSum x (largerEnd L i)-2)
  have hh : (L.localPlan (L.site i)).hasLow (L.step i) (largerEnd L i) = true := h.2.2.2
  have hn : 0 ≤ (Sites.chosen (exactRate L rx i):ℝ) := by
    rw [Sites.chosen,Rat.cast_mul]
    apply mul_nonneg sigma_nn
    have hu := (low_domain L rx i h.1).2.1
    apply Rat.cast_nonneg.mpr
    linarith only [hu,mul_le_mul_of_nonneg_left hu.le (by decide +kernel : 0 ≤ Sites.q),
      show 0 ≤ 1-Sites.κ-Sites.q*Sites.κ by decide +kernel]
  rw [lowBase,baseLow,lowFixed,lowShortfall,lowMixed,h.2.2.1]
  simp only [hh,ite_true,he,ite_false,true_and,add_zero]
  rw [Sites.Pb,Rat.cast_sub,contactCharge_cast,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,
    exactRate_cast,exactLarge_cast,hv]
  rw [Rat.cast_div,show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.γ = gamma from rfl]
  split
  · rw [ite_eq_right Bool.false_ne_true,Rat.cast_div,show ((5:ℚ):ℝ) = 5 by norm_num]
    exact le_add_of_nonneg_right hn
  rw [Rat.cast_zero,add_zero]
  exact le_add_of_nonneg_right hn

theorem reverse_partner (H : (𝒵).Selection) (ha : FarDirections L a)
    (hq : LowDirections L rx q) (hw : WitnessDirections L w) (h : soleReverse L i) :
    (cQ:ℝ)*chi*phiBill (Grid.excess x (largerEnd L i)) +
      extraNet rx H a (supplement L rx) i (largerEnd L i) + stopSaving L (largerEnd L i) ≤
        (Sites.Low.partnerPrice (smallAssigned L i) (exactLarge L rx i):ℝ) + wideSurcharge L rx i := by
  let A := supplement L rx
  let U := largerEnd L i
  have hu := (largerEnd_spec L i).1
  have ht := extra_stop rx H a A hu
  have he := endpoint_excess x _ (largerEnd_spec L i).2 (high_large_nn L i)
  have hg := gain_nn (Grid.excess x U) ((𝒵).incoming i U + A.inc i U + A.pair rx i U)
    (bonusRate_range L rx i U).1
  have hp := mul_nonneg gamma_nn (freeOutput_bounds L i U).1
  have hb := mul_nonneg gamma_nn (supplement_bound L rx i U).1
  rw [open_extra_net H rx ha hq hw (reverse_open h),Sites.Low.partnerPrice,
    ite_eq_right (reverse_large rx h).not_ge,lowBonus,wideSurcharge,
    ← show lowMixed L rx i = Sites.Low.isMixed (smallAssigned L i) (exactLarge L rx i) from rfl]
  obtain ⟨_,_,_,_,_,hE⟩ := low_domain L rx i h.1
  have hs (m : ℝ) : HeadSite.surcharge (Grid.excess x U) m ≤ max 0 (HeadSite.halfExtra (Grid.excess x U)) := by
    rw [HeadSite.surcharge]; split; exact le_rfl; exact le_max_left ..
  have hn : (0:ℝ) ≤ chi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ chi)
  have hs' := mul_le_mul_of_nonneg_left (hs ((𝒵).incoming i U + (A.inc i U + A.pair rx i U))) hn
  dsimp only [U,A] at hg hp hs' hb
  by_cases hm : lowMixed L rx i = true
  · rw [ite_eq_left hm,ite_eq_right (fun h => Bool.false_ne_true (h.1.symm.trans hm))]
    have hh := mixed_exterior (reverse_large rx h) hE
    rw [halfExterior,baseExterior,exactLarge_cast,← he] at hh
    dsimp only [A] at ht
    linarith only [ht,hh,hg,hp,hs',hb]
  rw [ite_eq_right hm,Rat.cast_mul,exactLarge_cast]
  have h' := plain_exterior h.2.1 ((exactLarge_cast L rx i).symm.trans_le (Rat.cast_le.mpr hE))
  rw [baseExterior,← he] at h'
  by_cases he' : largeEx L i ≤ (Sites.yPlus:ℝ)
  · rw [ite_eq_left ⟨Bool.eq_false_iff.mpr hm,he'⟩,← he]
    dsimp only [A] at ht
    linarith only [ht,h',hg,hp,hs',hb]
  rw [ite_eq_right (fun h => he' h.2),← he]
  have ho : A.inc i (largerEnd L i) = 0 := by
    change freeOutput _ _ _ = 0
    exact ite_eq_right (fun hh => h.2.1.not_ge ((largerEnd_spec L i).2.symm.trans_le hh.1.2.2.1.2.2))
  have hma : A.mate i (largerEnd L i) = 0 :=
    ite_eq_right (fun hh => h.2.1.not_ge ((largerEnd_spec L i).2.symm.trans_le
      (hh.2.2.2.resolve_right (fun t => hm t.1))))
  have h0 : (𝒵).incoming i (largerEnd L i) = 0 := by
    rw [incoming,ite_eq_right (fun t => he' ((largerEnd_spec L i).2.symm.trans_le t.1))]
  rw [h0,ho,ExtraAttachments.Valid.no_upper rx A (reverse_open h),hma] at ht
  simp only [HeadSite.surcharge,lt_self_iff_false,ite_false,mul_zero,add_zero] at ht
  dsimp only [A] at ht
  linarith only [ht,h',hg,hp,hb]
end Reservations.Assembly
