import Reservations.SiteNeedyDue
import Reservations.SiteNeedyValid
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# One additional direction for two needy members (§12)

At a low step with both members needy, their mutual pair can be kept
alongside one outgoing contact. The new contact does not increase incoming
volume. Use it only when both mate requests are active, so the flags used
for root restoration are unchanged.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w

def sideEntry (L : D.Schedules hx) (i : Fin L.m) :=
  (L.localPlan (L.site i)).sideCredit (L.step i)

def sideEligible (L : D.Schedules hx) (i : Fin L.m) :=
  selectedOpen L i ∧ oneSideNeedy L i ∧ sideEntry L i < 1 ∧ 0 < mateMass L i

def sideSharing (L : D.Schedules hx) (i : Fin L.m) :=
  selectedOpen L i ∧ twoNeedy L i ∧ (∀ U, freeOutput L i U = 0) ∧ 0 < mateMass L i

def sideChoices (L : D.Schedules hx) (i : Fin L.m) : Finset ℝ :=
  insert 0 (((L.step i).ends ×ˢ (L.localPlan (L.site i)).final).image
    (fun uv => min 1 ((L.site i).link uv.1 uv.2)))

theorem side_choices_nonempty (L : D.Schedules hx) (i : Fin L.m) : (sideChoices L i).Nonempty :=
  ⟨0,mem_insert_self ..⟩

def sideBest (L : D.Schedules hx) (i : Fin L.m) :=
  (sideChoices L i).max' (side_choices_nonempty L i)

def sideAvailable (L : D.Schedules hx) (i : Fin L.m) :=
  sideSharing L i ∧ ∃ U ∈ (L.step i).ends, ∃ V ∈ (L.localPlan (L.site i)).final,
    (L.site i).graph.Adj U V ∧ sideBest L i ≤ (L.site i).link U V

def sideSource (L : D.Schedules hx) (i : Fin L.m) :=
  if ∃ V ∈ (L.localPlan (L.site i)).final,
      (L.site i).graph.Adj (L.U i) V ∧ sideBest L i ≤ (L.site i).link (L.U i) V
    then L.U i else L.V i

def sideOutput (L : D.Schedules hx) (i : Fin L.m) (U : Piece (n+1)) :=
  if sideAvailable L i ∧ U = sideSource L i then sideBest L i else 0

def fundedSupplement (L : D.Schedules hx) (rx : RationalData x) : ExtraAttachments L :=
  { supplement L rx with out := fun i U => freeOutput L i U + sideOutput L i U }

theorem side_entry_bounds (L : D.Schedules hx) (i : Fin L.m) :
    0 ≤ sideEntry L i ∧ sideEntry L i ≤ 1 :=
  (L.localPlan _).sideCredit_bounds hx (L.in_plan i)

theorem side_requested_bounds (L : D.Schedules hx) (i : Fin L.m) :
    0 ≤ sideBest L i ∧ sideBest L i ≤ 1 := by
  constructor
  · exact le_max' _ _ (mem_insert_self ..)
  have hm : sideBest L i ∈ sideChoices L i := max'_mem ..
  rcases mem_insert.mp hm with h|h
  · exact h.trans_le zero_le_one
  obtain ⟨uv,_,he⟩ := mem_image.mp h
  exact he.symm.trans_le (min_le_left ..)

theorem side_source_spec (hs : sideAvailable L i) :
    sideSource L i ∈ (L.step i).ends ∧ ∃ V ∈ (L.localPlan (L.site i)).final,
      (L.site i).graph.Adj (sideSource L i) V ∧
      sideBest L i ≤ (L.site i).link (sideSource L i) V := by
  rw [sideSource]
  split
  next h => exact ⟨mem_insert_self ..,h⟩
  next h =>
    obtain ⟨U,hu,hv⟩ := hs.2
    rcases mem_insert.mp hu with rfl|hu
    · exact (h hv).elim
    rw [mem_singleton.mp hu] at hv
    exact ⟨mem_insert_of_mem (mem_singleton_self _),hv⟩

theorem side_sharing (hs : sideEligible L i) : sideSharing L i := by
  refine ⟨hs.1,hs.2.1.2,?_,hs.2.2.2⟩
  intro U
  rw [freeOutput,ite_eq_right]
  intro h
  have hp : (L.step i).increase (L.site i) = 0 := h.1.2.1.1
  exact zero_ne_one (hp.symm.trans hs.2.1.1)

theorem side_free_zero (hs : sideSharing L i) (U : Piece (n+1)) :
    freeOutput L i U = 0 := hs.2.2.1 U

theorem side_unassigned (hs : sideSharing L i) (hu : U ∈ (L.step i).ends) :
    unassigned L i U := by
  rcases mem_insert.mp hu with rfl|hv
  · exact hs.2.1.1
  rw [mem_singleton.mp hv]
  exact hs.2.1.2

theorem side_output_nn (L : D.Schedules hx) (i : Fin L.m) (U : Piece (n+1)) :
    0 ≤ sideOutput L i U := ite_nonneg (side_requested_bounds L i).1 le_rfl

def sideRefund (L : D.Schedules hx) (i : Fin L.m) :=
  (gamma:ℝ) * (sideOutput L i (L.U i) + sideOutput L i (L.V i))

def sideReceipt (L : D.Schedules hx) (i : Fin L.m) := L.price i * sideRefund L i

theorem side_refund_nn (L : D.Schedules hx) (i : Fin L.m) : 0 ≤ sideRefund L i :=
  mul_nonneg gamma_nn (add_nonneg (side_output_nn L i _) (side_output_nn L i _))

theorem side_receipt_nn (L : D.Schedules hx) (i : Fin L.m) : 0 ≤ sideReceipt L i :=
  mul_nonneg (D.positive _).le (side_refund_nn L i)

theorem side_output_pos (h : 0 < sideOutput L i U) :
    sideAvailable L i ∧ U = sideSource L i := by
  by_contra hn
  rw [sideOutput,ite_eq_right hn] at h
  exact lt_irrefl 0 h

theorem side_supplement_head (L : D.Schedules hx) (rx : RationalData x) :
    (fundedSupplement L rx).inc = (supplement L rx).inc ∧
    (fundedSupplement L rx).pair rx = (supplement L rx).pair rx ∧
    (fundedSupplement L rx).en rx = (supplement L rx).en rx := ⟨rfl,rfl,rfl⟩

theorem side_source_used (H : (𝒵).Selection) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hs : sideAvailable L i)
    (h : 0 < H.outgoing i U + (fundedSupplement L rx).out i U) :
    U = sideSource L i := by
  change 0 < H.outgoing i U + (freeOutput L i U + sideOutput L i U) at h
  rw [side_free_zero hs.1,zero_add] at h
  have ho : H.outgoing i U ≤ 0 := not_lt.mp fun hp => by
    have hu := outgoing_end H hp
    have hz := unassigned_out H hq hw hs.1.1.1 hu (side_unassigned hs.1 hu)
    exact hp.ne hz.symm
  exact (side_output_pos (show 0 < sideOutput L i U by linarith only [h,ho])).2

theorem fundedSupplement_valid (H : (𝒵).Selection) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) : (fundedSupplement L rx).Valid H where
  bounds i U := by
    have hf := freeOutput_bounds L i U
    refine ⟨hf.1,le_add_of_nonneg_right (side_output_nn L i U),?_,supplement_bound L rx i U⟩
    change freeOutput L i U + sideOutput L i U ≤ 1
    rw [sideOutput]
    split
    · rename_i h
      rw [side_free_zero h.1.1,zero_add]
      exact (side_requested_bounds L i).2
    rw [add_zero]
    exact hf.2
  active i U h := by
    rcases h with h|h
    · change 0 < freeOutput L i U + sideOutput L i U at h
      rcases (side_output_nn L i U).eq_or_lt with hz|hp
      · rw [← hz,add_zero] at h
        exact supplement_active (rx := rx) (i := i) (U := U) (.inl h)
      obtain ⟨hs,rfl⟩ := side_output_pos hp
      exact ⟨hs.1.1.1,(side_source_spec hs).1⟩
    exact supplement_active (rx := rx) (i := i) (U := U) (.inr h)
  attach i U h := by
    change 0 < freeOutput L i U + sideOutput L i U at h
    rcases (side_output_nn L i U).eq_or_lt with hz|hp
    · rw [← hz,add_zero] at h
      obtain ⟨⟨v,hf,he,hm⟩,ho,hw'⟩ := (supplement_valid H hq hw).attach i U h
      refine ⟨⟨v,hf,he,?_⟩,ho,hw'⟩
      change freeOutput L i U + sideOutput L i U ≤ _
      rw [← hz,add_zero]
      exact hm
    obtain ⟨hs,rfl⟩ := side_output_pos hp
    obtain ⟨hu,v,hf,he,hm⟩ := side_source_spec hs
    refine ⟨⟨v,hf,he,?_⟩,unassigned_out H hq hw hs.1.1.1 hu (side_unassigned hs.1 hu),
      outside_witness_zero hw (ExtraAttachments.lowOpen_off hs.1.1.1)⟩
    change freeOutput L i _ + sideOutput L i _ ≤ _
    rw [side_free_zero hs.1,zero_add,sideOutput,ite_eq_left ⟨hs,rfl⟩]
    exact hm
  incoming _ _ := supplement_range H hq
  compatible i h := by
    obtain ⟨hw',hold⟩ := (supplement_valid H hq hw).compatible i h
    refine ⟨hw',?_⟩
    intro U V hU hV
    by_cases hs : sideAvailable L i
    · exact (side_source_used H hq hw hs hU).trans (side_source_used H hq hw hs hV).symm
    apply hold
    · change 0 < H.outgoing i U + (freeOutput L i U + sideOutput L i U) at hU
      rw [sideOutput,ite_eq_right (fun k => hs k.1),add_zero] at hU
      exact hU
    change 0 < H.outgoing i V + (freeOutput L i V + sideOutput L i V) at hV
    rw [sideOutput,ite_eq_right (fun k => hs k.1),add_zero] at hV
    exact hV

theorem side_output_sum (hs : sideAvailable L i) :
    sideOutput L i (L.U i) + sideOutput L i (L.V i) = sideBest L i := by
  have hne : L.U i ≠ L.V i := (L.avail i).adj.ne
  rcases mem_insert.mp (side_source_spec hs).1 with h|h
  · have h' : sideSource L i = L.U i := h
    simp [sideOutput,hs,h',hne.symm]
  have h' : sideSource L i = L.V i := mem_singleton.mp h
  simp [sideOutput,hs,h',hne]

theorem side_refund_link (hs : sideSharing L i)
    (hu : U ∈ (L.step i).ends) (hv : V ∈ (L.localPlan (L.site i)).final) :
    (gamma:ℝ) * min 1 ((L.site i).link U V) ≤ sideRefund L i := by
  have hx₀ : min 1 ((L.site i).link U V) ≤ sideBest L i :=
    le_max' (sideChoices L i) (min 1 ((L.site i).link U V)) (by
      rw [sideChoices]
      exact mem_insert_of_mem (mem_image.mpr ⟨(U,V),mem_product.mpr ⟨hu,hv⟩,rfl⟩))
  rcases le_or_gt (sideBest L i) 0 with hlo|hhi
  · exact (mul_nonpos_of_nonneg_of_nonpos gamma_nn (hx₀.trans hlo)).trans (side_refund_nn L i)
  have hm : sideBest L i ∈ sideChoices L i := max'_mem ..
  obtain ⟨⟨A,B⟩,hab,hv⟩ := mem_image.mp ((mem_insert.mp hm).resolve_left hhi.ne')
  have hmass : sideBest L i ≤ (L.site i).link A B := hv.symm.trans_le (min_le_right ..)
  have hag : (L.site i).graph.Adj A B := by
    by_contra h
    exact hhi.not_ge (hmass.trans_eq ((L.site i).link_zero h))
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have ht : sideAvailable L i := ⟨hs,A,ha,B,hb,hag,hmass⟩
  rw [sideRefund,side_output_sum ht]
  exact mul_le_mul_of_nonneg_left hx₀ gamma_nn

end Reservations.Assembly
