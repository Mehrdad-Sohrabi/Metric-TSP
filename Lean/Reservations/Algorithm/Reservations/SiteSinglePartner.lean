import Reservations.SiteExtraPriceLe
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The assigned partner of an assigned selected member in the low rows
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 1450000
set_option maxRecDepth 4600
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {T : Finset (Label (n+1))} {A : ExtraAttachments L}
local notation "𝒵" => fundedRequests L p q t l w

def singleAssigned (L : D.Schedules hx) (i : Fin L.m) :=
  (L.trial i).z < (k0:ℝ) ∧ (y:ℝ) < largeEx L i ∧ smallAssigned L i = true ∧ largeAssigned L i = true

theorem ordinary_stopped {Z : SiteRequests L} (H : Z.Selection) (rx : RationalData x)
    (ha : FarDirections L a) {i : Fin L.m} {U : Piece (n+1)}
    (hu : U ∈ (L.step i).ends) (hi : Z.incoming i U = 0) :
    H.suppressedAdd (farPortion L a) i U - H.stoppedAt rx a i U + stopSaving L U ≤
      (gamma:ℝ)*Grid.excess x U/2 := by
  have h0 : 0 ≤ Grid.excess x U := by
    rw [HeadPole.child_excess_eq (L.site i) (L.removal_parent i hu)]
    exact (L.site i).child_excess hx (L.removal_parent i hu)
  have root : Z.rootAdd i U = (gamma:ℝ)*HeadT1.refund x (Fin.last n) U := by
    simp only [rootAdd,headAdd,HeadT1.refund,HeadT1.rootOrRestore,hi,HeadSite.surcharge,lt_self_iff_false,
      ite_false,mul_zero,add_zero]
    split <;> simp
  have he := H.suppressed_refund ha i hu
  rw [stopSaving]
  split
  next h => linarith only [root,he,H.live_stopped rx a i h]
  have hh : HeadT1.refund x (Fin.last n) U ≤ Grid.excess x U / 2 := by
    rw [HeadT1.refund]
    split
    · exact div_nonneg h0 (by norm_num)
    exact HeadT1.restore_half h0
  linarith only [root,he,H.liveRefund_le a i U,H.stoppedAt_nonneg rx a i U,
    mul_le_mul_of_nonneg_left hh gamma_nn]

theorem single_gt (rx : RationalData x) {i : Fin L.m} (hs : singleAssigned L i) :
    Sites.y < exactLarge L rx i := by
  apply (Rat.cast_lt (K:=ℝ)).mp
  rw [exactLarge_cast]; exact hs.2.1

theorem single_partner_price (H : (𝒵).Selection) (rx : RationalData x)
    (ha : FarDirections L a) {i : Fin L.m} (hs : singleAssigned L i) :
    (cQ:ℝ)*chi*phiBill (Grid.excess x (largerEnd L i)) +
      H.suppressedAdd (farPortion L a) i (largerEnd L i) - H.stoppedAt rx a i (largerEnd L i) +
      stopSaving L (largerEnd L i) ≤ (Sites.Low.partnerPrice true (exactLarge L rx i):ℝ) := by
  obtain ⟨_,_,_,_,_,hE⟩ := low_domain L rx i hs.1
  have hb := single_gt rx hs
  have hv := (largerEnd_spec L i).1
  have he := endpoint_excess x _ (largerEnd_spec L i).2 (high_large_nn L i)
  rw [Sites.Low.partnerPrice,ite_eq_right hb.not_ge]
  split
  · have ht := mixed_exterior hb hE
    rw [halfExterior,baseExterior,exactLarge_cast] at ht
    have hh := H.stop_price rx ha hv
    rw [he] at hh ⊢
    linarith only [hh,ht]
  next ht =>
    rw [Sites.Low.isMixed,ite_eq_left rfl] at ht
    have hy : (Sites.yPlus:ℝ) < cutSum x (largerEnd L i)-2 := by
      rw [(largerEnd_spec L i).2,← exactLarge_cast L rx i]
      exact Rat.cast_lt.mpr (lt_of_not_ge (fun h => ht (decide_eq_true h)))
    have h0 : (𝒵).incoming i (largerEnd L i) = 0 := by
      rw [incoming,ite_eq_right (fun h => hy.not_ge h.1)]
    have hh := ordinary_stopped H rx ha hv h0
    have ht' := plain_exterior hs.2.1 ((exactLarge_cast L rx i).symm.trans_le (Rat.cast_le.mpr hE))
    rw [baseExterior] at ht'
    rw [he] at hh ⊢
    rw [Rat.cast_mul,exactLarge_cast]
    linarith only [hh,ht']

theorem other_paid (rx : RationalData x) {i : Fin L.m} (hs : singleAssigned L i) (b : ℝ) :
    (Sites.Low.other (Sites.Low.isMixed true (exactLarge L rx i))
      (exactRate L rx i) (exactSmall L rx i) (exactLarge L rx i) : ℝ) ≤
      lowBase L rx i (largerEnd L i) b := by
  have hv := (largerEnd_spec L i).2
  have he := not_le.mpr (hv.symm ▸ hs.2.1 : (y:ℝ) < cutSum x (largerEnd L i)-2)
  have hh : (L.localPlan (L.site i)).hasLow (L.step i) (largerEnd L i) = true := hs.2.2.2
  rw [lowBase,baseLow,lowFixed,lowShortfall,lowMixed,hs.2.2.1]
  simp only [hh,ite_true,he,ite_false,true_and,add_zero]
  rw [Sites.Low.other]
  split
  · rw [Rat.cast_min]
    refine le_trans (min_le_right ..) (le_of_eq ?_)
    rw [Rat.cast_add,Rat.cast_sub,contactCharge_cast,Rat.cast_div,Rat.cast_mul,Rat.cast_mul,
      Rat.cast_sub,Rat.cast_one,exactRate_cast,exactLarge_cast,hv]
    norm_num [Sites.γ,Column.gamma,Column.J,Column.t,Column.p,Column.mu,Column.rho,
      Sites.p,Sites.μ,Sites.t,Sites.ρ]
    rfl
  rw [Rat.cast_min]
  refine le_trans (min_le_right ..) (le_of_eq ?_)
  rw [Rat.cast_add,Sites.Pb,Rat.cast_sub,contactCharge_cast,Rat.cast_mul,Rat.cast_sub,
    Rat.cast_one,exactRate_cast,exactLarge_cast,hv]
  norm_num [Sites.γ,Column.gamma,Column.J,Column.t,Column.p,Column.mu,Column.rho,
    Sites.p,Sites.μ,Sites.t,Sites.ρ]
  rfl
end Reservations.Assembly
