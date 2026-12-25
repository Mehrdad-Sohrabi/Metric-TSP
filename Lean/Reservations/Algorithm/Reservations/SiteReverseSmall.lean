import Reservations.SiteSoleRequired
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The sole selected needy member with assigned partner in §12. -/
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




def soleReverse (L : D.Schedules hx) (i : Fin L.m) :=
  (L.trial i).z < (k0:ℝ) ∧ (y:ℝ) < largeEx L i ∧ smallAssigned L i = false ∧ largeAssigned L i = true

theorem reverse_open (h : soleReverse L i) : lowOpen L i := ⟨h.1,.inl h.2.2.1⟩

theorem reverse_large (rx : RationalData x) (h : soleReverse L i) : Sites.y < exactLarge L rx i := by
  apply (Rat.cast_lt (K:=ℝ)).mp
  rw [exactLarge_cast]; exact h.2.1

def reverseDemand (L : D.Schedules hx) (i : Fin L.m) :=
  if keepMate L i then (Sites.G₂credit:ℝ) + (gamma:ℝ)*shortLoss L i
  else 2*(gamma:ℝ)*missingAt L i (smallerEnd L i)
theorem reverse_needy (H : (𝒵).Selection) (ha : FarDirections L a)
    (hq : LowDirections L rx q) (hw : WitnessDirections L w) (h : soleReverse L i)
    (hs : smallAssigned L i = false) :
    (gamma:ℝ)*(1-(L.trial i).z)/2 +
      (Sites.bonus (Sites.Low.coeff (exactSmall L rx i)) (exactSmall L rx i)
        (1-exactRate L rx i):ℝ) -
      lowBase L rx i (smallerEnd L i) (q i (smallerEnd L i)) +
      (cQ:ℝ)*chi*phiBill (Grid.excess x (smallerEnd L i)) +
      extraNet rx H a (supplement L rx) i (smallerEnd L i) + stopSaving L (smallerEnd L i) +
      (Sites.G₂credit:ℝ) ≤
        (Sites.Ss:ℝ)*exactSmall L rx i + reverseDemand L i := by
  let B := supplement L rx
  let U := smallerEnd L i
  obtain ⟨_,_,h0,hy,_⟩ := low_domain L rx i h.1
  have hj := (smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm
  have hu := (smallerEnd_spec L i).1
  have he := extra_selected rx H a B hu hj h0 hy
  have hr : bonusRate L rx i U = (Sites.Low.assignedCoeff (exactSmall L rx i):ℝ) := by
    rw [bonusRate,ite_eq_right (ExtraAttachments.lowOpen_off (reverse_open h)),ite_eq_left h.1,ite_eq_left rfl]
  have hm := ExtraAttachments.Valid.no_upper rx B (reverse_open h) U
  have hn : (L.localPlan (L.site i)).hasLow (L.step i) (smallerEnd L i) = false := hs
  have hb : lowBase L rx i (smallerEnd L i) (q i (smallerEnd L i)) = 0 := by
    simp [lowBase,baseLow,lowFixed,lowShortfall,hn]
  have hv : freeOutput L i U + B.mate i U ≤ (𝒵).incoming i U + B.inc i U + B.pair rx i U := by
    rw [hm]; exact add_le_add (le_add_of_nonneg_left ((𝒵).incoming_bounds _ _).1) le_rfl
  have law (d : ℝ) (hd : 0 ≤ d) (hle : 1-(L.trial i).z-(freeOutput L i U+B.mate i U) ≤ d) :
      (Sites.bonus (Sites.Low.coeff (exactSmall L rx i)) (exactSmall L rx i)
        (1-exactRate L rx i):ℝ) ≤ (gamma:ℝ)/2*Column.phi*exactSmall L rx i +
          lowBonus (bonusRate L rx) (𝒵) B.inc (B.pair rx) i U + (gamma:ℝ)*d/2 :=
    low_activation H B rx hj h0 hy hr (Sites.Low.bonus_bounds h0).1
      (Sites.Low.coeff_le_assigned _) (1-exactRate L rx i) hv
      (by rw [Rat.cast_sub,Rat.cast_one,exactRate_cast]; exact hle) hd
  rw [hb,open_extra_net H rx ha hq hw (reverse_open h),reverseDemand]
  have ho := (freeOutput_bounds L i U).1
  split
  next hk =>
    have hh : B.mate i U = mateMass L i := ite_eq_left ⟨reverse_open h,hk,hu,
      .inl ((smallerEnd_spec L i).2.trans_le (high_small_bound L i))⟩
    have hpair : 1-(L.trial i).z-shortLoss L i ≤ mateMass L i := le_max_right ..
    have hg := law _ (shortLoss_nn L i) (by linarith only [ho,hh,hpair])
    dsimp only [B,U] at he hg hh ho
    rw [hh]
    linarith only [he,hg,mul_le_mul_of_nonneg_left hpair gamma_nn,mul_nonneg gamma_nn ho]
  next hk =>
    have hf := (output_present L i hu hk hs).2.2
    have hp : 0 ≤ B.mate i U := (supplement_bound L rx i U).1
    have h₀ : (f:ℝ) ≤ fH := by norm_num [f,fH]
    have hg := law ((fH:ℝ)-f+missingAt L i U)
      (add_nonneg (sub_nonneg.mpr h₀) (missingAt_nn L i U))
      (by dsimp only [U] at *; linarith only [hf,hp,(L.valid i).2.2.2])
    have hG : (Sites.G₂credit:ℝ) = 3*(gamma:ℝ)*(1-(fH:ℝ))/2 -
        (gamma:ℝ)*(1-(f:ℝ))/2 - (gamma:ℝ)*((fH:ℝ)-f)/2 := by
      rw [Sites.G₂credit,Sites.G₁,Sites.G]; push_cast; rfl
    dsimp only [B,U] at he hg hp
    rw [hG,hf]
    linarith only [he,hg,mul_nonneg gamma_nn hp,mul_le_mul_of_nonneg_left (L.valid i).2.2.2 gamma_nn]
end Reservations.Assembly
