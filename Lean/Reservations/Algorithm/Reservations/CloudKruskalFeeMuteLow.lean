import Reservations.ProposalNextOpen
import Reservations.SpokeAdvanceCheapPlan
import Reservations.CloudKruskalFeeMuteFunds
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Restoration and the full component fee at low sites. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 3900000
set_option maxRecDepth 9400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w
open Exterior.Controls.Region (φ phiBill)


variable {a : Fin L.m → ℝ}

theorem muted_low_data (H : (𝒵).Selection)
    (ha : FarDirections L a) (hq : LowDirections L rx q) (_hw : WitnessDirections L w)
    (hz : (L.trial i).z < (k0:ℝ))
    (hout : H.outgoing i (L.V i) + (Cheap.plan L rx).far a i (L.V i) = 0) :
    lowOpen L i ∧ keepMate L i ∧ unassigned L i (L.V i) ∧ freeOutput L i (L.V i) = 0 := by
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have h : 0 ≤ freeOutput L i (L.V i) ∧ freeOutput L i (L.V i) ≤ (Cheap.plan L rx).out i (L.V i) := by
    refine ⟨(freeOutput_bounds L i _).1,?_⟩
    simp only [Cheap.plan,fundedSupplement]
    split
    · exact le_rfl
    exact le_add_of_nonneg_right (side_output_nn L i _)
  have non := H.outgoing_nn i (L.V i)
  have hn := far_nonnegative ha i (L.V i)
  rw [ExtraAttachments.far] at hout
  have hz' : H.outgoing i (L.V i) = 0 := by linarith only [h.1,h.2,hout,non,hn]
  have hf : freeOutput L i (L.V i) = 0 := by
    linarith only [h.1,h.2,hout,non,hn]
  have hu : unassigned L i (L.V i) := by
    rcases ((hq i).2 hz).1 _ hv with he | ⟨_,_,_,hp,_⟩
    · simp [unassigned,hasLow,he.2]
    have hq' := H.assigned_le i hv
    rw [low_pool_eq _ _ _ _ _ hz,hz'] at hq'
    have hs : (0:ℝ) ≤ Sites.aStar := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.aStar)
    exact ((hs.trans_lt hp).not_ge hq').elim
  refine ⟨⟨hz,?_⟩,⟨_,hv,hu,hf⟩,hu,hf⟩
  by_cases hb : (L.trial i).left ≤ (L.trial i).right
  · right
    rw [largeAssigned,largerEnd,ite_eq_left hb]
    exact hu
  left
  rw [smallAssigned,smallerEnd,ite_eq_right hb]
  exact hu

theorem muted_depleted (full : (L.localPlan (L.site i)).Full)
    (hi : lowOpen L i) (hk : keepMate L i)
    (hv : unassigned L i (L.V i)) (hn : ¬ (Cheap.plan L rx).en rx i (L.V i))
    (hd : (L.trial i).z < mateDifference x (L.step i))
    (hu : cutSum x (L.U i)-2 ≤ (y:ℝ)) :
    1.003 + 1.245 * high (L.site i) (L.step i) + componentFees L i ≤
      siteY L L.sideCredit i := by
  have hm : mateMass L i ≤ 0 := by
    apply le_of_not_gt
    intro h
    have he : mateEligible L i rx (L.U i) := ⟨hi,hk,mem_insert_self ..,.inl hu⟩
    have eq : (Cheap.plan L rx).mate i (L.U i) = mateMass L i := ite_eq_left he
    exact hn (.inr (.inr ⟨rfl,eq.symm ▸ h⟩))
  have hl : 0.784 ≤ shortLoss L i := by
    have hh : 1-(L.trial i).z-shortLoss L i ≤ 0 := (le_max_right ..).trans hm
    linarith only [hh,hi.1,show (k0:ℝ) ≤ 0.216 by norm_num [k0]]
  by_cases hp : L.Principal i
  · rw [componentFees,show (L.step i).increase (L.site i) = 0 from hp,Nat.cast_zero,mul_zero,add_zero]
    have hh : high (L.site i) (L.step i) ≤ shortLoss L i :=
      le_add_of_nonneg_left (L.valid i).2.1
    by_cases hd' : (L.localPlan (L.site i)).D ≤ 0
    · linarith only [zero_simple L i hp hd',hl,hh]
    linarith only [primary_simple L i ⟨hp,lt_of_not_ge hd'⟩,hl,hh,hd,(L.valid i).2.2.2,
      show (0.16:ℝ) ≤ f by norm_num [f]]
  rw [shortLoss] at hl
  linarith only [secondary_simple L i full hi hp,no_unassigned_charge hv,hl,
    (L.valid i).2.2.1,needy_rates.2.2.2.1]

theorem muted_low_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full)
    (hq : LowDirections L rx q) (hw : WitnessDirections L w)
    (hi : lowOpen L i) (hk : keepMate L i) (hv : unassigned L i (L.V i))
    (hf : freeOutput L i (L.V i) = 0)
    (hn : ¬ (Cheap.plan L rx).en rx i (L.V i))
    (hd : (L.trial i).z < mateDifference x (L.step i)) :
    revisedPrice rx H E a (supplement L rx) i + (componentFees L i +
      (gamma:ℝ) * HeadT1.restore (Grid.excess x (L.V i))) ≤ 0 := by
  have hv₀ : 0 ≤ (L.trial i).right := (high_small_nn L i).trans (min_le_right ..)
  have he : Grid.excess x (L.V i) = (L.trial i).right :=
    endpoint_excess x _ rfl hv₀
  have hvr : (L.trial i).right ≤ largeEx L i := le_max_right ..
  have hhalf := mul_le_mul_of_nonneg_left (HeadT1.restore_half hv₀) gamma_nn
  rw [he]
  by_cases hy : largeEx L i ≤ (y:ℝ)
  · have h : selectedOpen L i := ⟨hi,hy⟩
    have hp := revised_open_price H E ha full hq hw h
    have hu : cutSum x (L.U i)-2 ≤ (y:ℝ) := (le_max_left (L.trial i).left (L.trial i).right).trans hy
    have hh := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
    have hj := kept_simple L rx i h hk
    have ht : (L.trial i).b ≤ 0.366 :=
      (L.valid i).2.2.1.trans (by norm_num [Column.theta])
    have small : pairShort L i ≤ 0.17 + high (L.site i) (L.step i) := by
      rw [pairShort,shortLoss]
      exact max_le (by linarith only [hh]) (by linarith only [(L.valid i).2.2.1])
    have total : openTotal L rx i ≤ 0.9322 + high (L.site i) (L.step i) := by
      rw [shortLoss] at hj
      linarith only [hh,hj,ht,small,(freeOutput_bounds L i (L.U i)).1,
        (freeOutput_bounds L i (L.V i)).1]
    have hM : 0 ≤ lowMargin L rx (smallAssigned L i) i := by
      linarith only [low_margin_bound L rx i,(L.valid i).2.2.2]
    have hr := mul_le_mul_of_nonneg_right needy_rates.2.1 hv₀
    linarith only [hp,total,hM,unusedFixed_nonneg L i,no_unassigned_charge hv,savingPair_nonneg L i,
      muted_depleted (full _) hi hk hv hn hd hu,correction_bound L i,hr,hhalf,hvr,hy,
      show (y:ℝ) ≤ 0.283 by norm_num [y]]
  have hy' := lt_of_not_ge hy
  have paid := paid_kept_price H E ha full hq hw hi hk hv hy'
  obtain ⟨b₁,b₂,b₃⟩ := kept_cost_bounds rx hi
  by_cases hu : cutSum x (L.U i)-2 ≤ (y:ℝ)
  · have hD := muted_depleted (full _) hi hk hv hn hd hu
    have upper := Rat.cast_le (K := ℝ) |>.mpr (low_domain L rx i hi.1).2.2.2.2.2
    rw [exactLarge_cast] at upper
    linarith only [paid,b₂,hD,hhalf,savingPair_nonneg L i,hvr,upper,
      show (Sites.aH:ℝ) ≤ 0.493 by norm_num [Sites.aH],
      mul_le_mul_of_nonneg_right needy_rates.2.1 hv₀,((L.localPlan _).high_bounds hx (L.in_plan i)).1]
  have small : (L.trial i).right ≤ (y:ℝ) := (L.selected i).eligible.1.resolve_left hu
  have order : ¬ (L.trial i).left ≤ (L.trial i).right := fun h => hu (h.trans small)
  have stop : geometricStop L (largerEnd L i) := by
    rw [largerEnd,ite_eq_right order]
    exact tested_stops L i
  have hm : 0 ≤ stopSaving L (smallerEnd L i) := by
    rw [stopSaving,endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i)]
    exact ite_nonneg (div_nonneg (mul_nonneg gamma_nn (high_small_nn L i)) (by norm_num)) le_rfl
  have saved : (gamma:ℝ)*largeEx L i/2 ≤ savingPair L i := by
    have hs : stopSaving L (largerEnd L i) = (gamma:ℝ)*largeEx L i/2 := by
      rw [stopSaving,ite_eq_left stop,endpoint_excess x _ (largerEnd_spec L i).2 (high_large_nn L i)]
    rw [savingPair,hs]
    exact le_add_of_nonneg_left hm
  by_cases hp : L.Principal i
  · have hb := mute_primary_payment (full _) hi hv small hf hp hd
    linarith only [paid,b₁,hb,hhalf,saved,mul_le_mul_of_nonneg_left hvr gamma_nn]
  have hb := mute_secondary_payment (full _) hi hv hp hd
  rw [smallEx,min_eq_right (le_of_not_ge order)] at b₃
  have hs : 0.064 ≤ savingPair L i := by
    have h0 := Grid.sc_le (by decide +kernel : 64/1000 ≤ gamma*y/2)
    push_cast at h0
    linarith only [h0,saved,mul_le_mul_of_nonneg_left hy'.le gamma_nn]
  linarith only [paid,b₃,hb,hhalf,hs]

end Reservations.Assembly
#print axioms Reservations.Assembly.muted_low_price

