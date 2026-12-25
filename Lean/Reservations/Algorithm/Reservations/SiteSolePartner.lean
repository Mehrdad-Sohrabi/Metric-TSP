import Reservations.SiteClassRequired
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The unassigned large member at low rates. -/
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

def soleOpen (L : D.Schedules hx) (i : Fin L.m) :=
  (L.trial i).z < (k0:ℝ) ∧ (y:ℝ) < largeEx L i ∧ largeAssigned L i = false

theorem sole_open (h : soleOpen L i) : lowOpen L i := ⟨h.1,.inr h.2.2⟩

theorem sole_held (h : soleOpen L i) : keepMate L i := by
  refine ⟨largerEnd L i,(largerEnd_spec L i).1,h.2.2,?_⟩
  rw [freeOutput]
  exact ite_eq_right (fun hg => h.2.1.not_ge ((largerEnd_spec L i).2.symm.trans_le hg.1.2.2.1.2.2))

theorem sole_large (rx : RationalData x) (h : soleOpen L i) : Sites.y < exactLarge L rx i := by
  apply (Rat.cast_lt (K:=ℝ)).mp
  rw [exactLarge_cast]; exact h.2.1

theorem mate_small (rx : RationalData x) (h : soleOpen L i) :
    (supplement L rx).mate i (smallerEnd L i) = mateMass L i :=
  ite_eq_left ⟨sole_open h,sole_held h,(smallerEnd_spec L i).1,
    .inl ((smallerEnd_spec L i).2.trans_le (high_small_bound L i))⟩

theorem mate_large (rx : RationalData x) (h : soleOpen L i) :
    (supplement L rx).mate i (largerEnd L i) =
      if lowMixed L rx i then mateMass L i else 0 := by
  by_cases hm : lowMixed L rx i = true
  · rw [ite_eq_left hm]
    exact ite_eq_left ⟨sole_open h,sole_held h,(largerEnd_spec L i).1,.inr ⟨hm,h.2.2⟩⟩
  rw [ite_eq_right hm]
  exact ite_eq_right (fun hh => h.2.1.not_ge ((largerEnd_spec L i).2.symm.trans_le
    (hh.2.2.2.resolve_right (fun t => hm t.1))))

theorem extra_stop (rx : RationalData x) (H : Z.Selection) (a : Fin L.m → ℝ)
    (A : ExtraAttachments L) (hu : U ∈ (L.step i).ends) :
    extraAdd rx H a A i U + stopSaving L U ≤
      (gamma:ℝ)*Grid.excess x U/2 + (chi:ℝ)*
        HeadSite.surcharge (Grid.excess x U) (Z.incoming i U + (A.inc i U + A.pair rx i U)) := by
  have h0 : 0 ≤ Grid.excess x U := by
    rw [HeadPole.child_excess_eq (L.site i) (L.removal_parent i hu)]
    exact (L.site i).child_excess hx (L.removal_parent i hu)
  have hn : (0:ℝ) ≤ chi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ chi)
  have ht := mul_le_mul_of_nonneg_left (HeadT1.restore_half h0) gamma_nn
  have hg := mul_nonneg gamma_nn h0
  have hh (m : ℝ) : 0 ≤ (chi:ℝ)*HeadSite.surcharge (Grid.excess x U) m := by
    refine mul_nonneg hn ?_
    rw [HeadSite.surcharge]
    split; exact le_max_left ..; exact le_rfl
  rw [extraAdd,enabledAdd,lowAt,stopSaving]
  by_cases hr : Fin.last n ∈ U
  · simp only [hr,ite_true,not_true_eq_false,false_and,ite_false]
    split <;> linarith only [hg,hh (Z.incoming i U + (A.inc i U + A.pair rx i U))]
  simp only [hr,not_false_eq_true,true_and,ite_false]
  by_cases ho : H.outgoing i U + A.far a i U = 0 ∧ ¬A.en rx i U
  · have h : ¬(A.en rx i U ∨ H.outgoing i U + A.far a i U ≠ 0) :=
      not_or.mpr ⟨ho.2,not_not.mpr ho.1⟩
    rw [ite_eq_left ho,ite_eq_right (fun h' => h h'.2)]
    split <;> linarith only [hg]
  have h : A.en rx i U ∨ H.outgoing i U + A.far a i U ≠ 0 := by tauto
  simp only [h,ho,and_true,ite_false]
  split <;> linarith only [ht]

theorem sole_partner (H : (𝒵).Selection) (ha : FarDirections L a)
    (hq : LowDirections L rx q) (hw : WitnessDirections L w) (h : soleOpen L i) :
    (cQ:ℝ)*chi*phiBill (Grid.excess x (largerEnd L i)) +
      extraNet rx H a (supplement L rx) i (largerEnd L i) + stopSaving L (largerEnd L i) -
      lowBase L rx i (largerEnd L i) (q i (largerEnd L i)) +
      (gamma:ℝ)*(supplement L rx).mate i (largerEnd L i)/2 ≤
        (Sites.Low.partnerPrice (smallAssigned L i) (exactLarge L rx i):ℝ) := by
  let A := supplement L rx
  let U := largerEnd L i
  have hu := (largerEnd_spec L i).1
  have ht := extra_stop rx H a A hu
  have he := endpoint_excess x _ (largerEnd_spec L i).2 (high_large_nn L i)
  have hg := gain_nn (Grid.excess x U) ((𝒵).incoming i U + A.inc i U + A.pair rx i U)
    (bonusRate_range L rx i U).1
  have hp := mul_nonneg gamma_nn (freeOutput_bounds L i U).1
  have ha₀ : (L.localPlan (L.site i)).hasLow (L.step i) (largerEnd L i) = false := h.2.2
  have hb : lowBase L rx i (largerEnd L i) (q i (largerEnd L i)) = 0 := by
    simp [lowBase,baseLow,lowFixed,lowShortfall,ha₀]
  rw [hb,open_extra_net H rx ha hq hw (sole_open h),Sites.Low.partnerPrice,
    ite_eq_right (sole_large rx h).not_ge,lowBonus,← show lowMixed L rx i = Sites.Low.isMixed (smallAssigned L i) (exactLarge L rx i) from rfl]
  obtain ⟨_,_,_,_,_,hE⟩ := low_domain L rx i h.1
  by_cases hm : lowMixed L rx i = true
  · rw [ite_eq_left hm]
    have hh := mixed_exterior (sole_large rx h) hE
    rw [halfExterior,baseExterior,exactLarge_cast,← he] at hh
    have hs (m : ℝ) : HeadSite.surcharge (Grid.excess x U) m ≤ max 0 (HeadSite.halfExtra (Grid.excess x U)) := by
      rw [HeadSite.surcharge]; split; exact le_rfl; exact le_max_left ..
    have hn : (0:ℝ) ≤ chi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ chi)
    have hs' := mul_le_mul_of_nonneg_left (hs ((𝒵).incoming i U + (A.inc i U + A.pair rx i U))) hn
    dsimp only [U,A] at hg hp hs' ht
    linarith only [ht,hh,hg,hp,hs']
  rw [ite_eq_right hm,Rat.cast_mul,exactLarge_cast,← he]
  have h' := plain_exterior h.2.1 ((exactLarge_cast L rx i).symm.trans_le (Rat.cast_le.mpr hE))
  rw [baseExterior,← he] at h'
  have ho : A.inc i (largerEnd L i) = 0 := by
    change freeOutput _ _ _ = 0
    exact ite_eq_right (fun hh => h.2.1.not_ge ((largerEnd_spec L i).2.symm.trans_le hh.1.2.2.1.2.2))
  rw [unassigned_in hq h.1 hu h.2.2,ho,ExtraAttachments.Valid.no_upper rx A (sole_open h),
    show A.mate i (largerEnd L i) = 0 by rw [show A = supplement L rx from rfl,mate_large rx h,ite_eq_right hm]] at ht
  simp only [HeadSite.surcharge,lt_self_iff_false,ite_false,mul_zero,add_zero] at ht
  dsimp only [U,A] at hg hp ht
  linarith only [ht,h',hg,hp]
end Reservations.Assembly
