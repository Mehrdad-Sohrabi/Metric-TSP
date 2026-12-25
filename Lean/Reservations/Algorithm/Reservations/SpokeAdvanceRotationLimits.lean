import Reservations.SpokeAdvanceRotationFamily
import Reservations.SiteNextTariff
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! The reversed active deficit includes the difference between the two
outside masses. On deactivation, the old forbidden-price bounds trade places. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Rotation
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {F : Finset (Fin L.m)}
open Bands.Region.Schedule

def shortfall (L : d.Schedules hx) (i : Fin L.m) :=
  partnerDeficit L i + mateDifference x (L.step i)

theorem shortfall_eq (L : d.Schedules hx) (i : Fin L.m) :
    1 + (L.step i).rate x + (cutSum x (L.V i) - 2) -
      (∑ e ∈ L.finalLabels i (L.V i), x e) = shortfall L i := by
  have hz : (L.step i).z x = 1 - (L.trial i).z - (L.trial i).b := by
    rw [← (L.trial_eq i).1,Incidence.Trial.z]; ring
  rw [shortfall,partnerDeficit,hz,outsideW_eq,rate_trial]
  change 1 + _ + (cutSum x (L.step i).V - 2) -
    (∑ e ∈ L.finalLabels i (L.step i).V, x e) = _
  ring

theorem shortfall_bound (h : connectorClass L i) :
    0 ≤ shortfall L i ∧ shortfall L i ≤ 0.145 :=
  ⟨add_nonneg (partner_nonneg L i) ((L.localPlan _).mateDifference_nn (L.in_plan i)),
    (deficit_control L i (direct_off L h.2.1).1).2.trans h.2.2.1.le⟩

variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
local notation "P" => plan W B.sites
local notation "D" => family B full
local notation "κ" => Windows.clipped d

def rates : Terms B.sites.card :=
  ⟨fun l => L.adjustedUnit (B.pick l), fun l => (L.step (B.pick l)).rate x,
   fun l => premiumCap L (B.pick l) (B.displaced l),
   fun l => shortfall L (B.pick l) + anchorFee L (B.pick l) (B.leftLink full l) +
     anchorFee L (B.pick l) (B.rightLink full l)⟩

variable (pass : Passes B full)
local notation "V" => valid B full pass

theorem on_eq (a : Fin B.sites.card → Action) (l : Fin B.sites.card) (hon : a l = .on) :
    ((V).tests a).S l ⊆ cutEdges (((V).tests a).U l) ∧
    ((V).tests a).deficit x l ((L.step (B.pick l)).rate x) = shortfall L (B.pick l) := by
  have hU : ((V).tests a).U l = L.V (B.pick l) := by
    change (D).tested l (a l) = _
    rw [hon]
    exact (rotated W (B.mem l)).1
  have hS : ((V).tests a).S l = L.finalLabels (B.pick l) (L.V (B.pick l)) :=
    ((D).crossing_mixed pass hon).2
  rw [Ranked.deficit,hU,hS,shortfall_eq]
  exact ⟨(final_subset L _).trans (between_sub_cut (L.principal_disjoint_V _)),rfl⟩

theorem off_left (a : Fin B.sites.card → Action) (l : Fin B.sites.card) (hl : a l = .offLeft) :
    ((V).tests a).forbidden x l ≤ 0.063 := by
  obtain ⟨u,v,_⟩ := rotated W (B.mem l)
  have cc : (P).C = L.C := W.principal
  have hS : ∀ f ∈ (D).S l (a l), Links ((P).U (B.pick l))
      ((P).W (B.pick l) ∪ (P).C (B.pick l)) f := by
    intro f hf
    rw [hl] at hf
    rw [u,v,cc]
    exact (mem_filter.mp hf).2
  have heq := (D).allowed_offLeft a (V).cover ((V).disp a) hl hS
  refine Ranked.forbiddenW_le ((V).tests a)
    (connector_inputs L _ (B.inc _ (B.mem l)).1).2.1 l ?_ ?_
  · change (D).tested l (a l) = _
    rw [hl]
    exact u
  · change (D).mixAllowed a l = _
    rw [heq,hl] <;> rfl

theorem off_right (a : Fin B.sites.card → Action) (l : Fin B.sites.card) (hl : a l = .offRight) :
    ((V).tests a).forbidden x l ≤ 0.063 := by
  obtain ⟨u,v,_⟩ := rotated W (B.mem l)
  have cc : (P).C = L.C := W.principal
  have hS : ∀ f ∈ (D).S l (a l), Links ((P).W (B.pick l))
      ((P).U (B.pick l) ∪ (P).C (B.pick l)) f := by
    intro f hf
    rw [hl] at hf
    rw [u,v,cc]
    exact (mem_filter.mp hf).2
  have heq := (D).allowed_offRight a (V).cover ((V).disp a) hl hS
  refine Ranked.forbidden_le ((V).tests a)
    (connector_inputs L _ (B.inc _ (B.mem l)).1).1 l ?_ ?_
  · change (D).tested l (a l) = _
    rw [hl]
    exact v
  · change (D).mixAllowed a l = _
    rw [heq,hl] <;> rfl

theorem limits (a : Fin B.sites.card → Action) (l : Fin B.sites.card) :
    ((V).orders a).Limits x (κ) (rates B full) l := by
  have good := (B.inc _ (B.mem l)).1
  have hu := (connector_inputs L _ good).1
  obtain ⟨nonneg,small⟩ := shortfall_bound good
  obtain ⟨lo,hi,hb,hr⟩ := W.limits_prices (B.pick l)
  refine ⟨hu.rate_low,hu.rate_high,(L.adjustedUnit_pos _).le,lo,min_le_left _ _,?_,?_,?_⟩
  · exact add_nonneg (add_nonneg nonneg (surcharge_nn ..)) (surcharge_nn ..)
  · intro h
    have he : a l = .on := (mem_filter.mp h).2
    obtain ⟨sub,defeq⟩ := on_eq B full pass a l he
    refine ⟨sub,defeq.trans_le small,anchorFee L (B.pick l) (B.leftLink full l),
      anchorFee L (B.pick l) (B.rightLink full l),surcharge_nn ..,?_,?_,?_⟩
    · change (κ) ((D).fixedOf l (a l)) ≤ _
      rw [he]
      exact (Routed.clip_contact (mem_insert_self ..)
        (L.final_sub _ _ (B.first full l).final)).le
    · change (κ) ((D).reserved l (a l)) ≤ _
      rw [he]
      exact (Routed.clip_contact (mem_insert_of_mem (mem_singleton_self _))
        (L.final_sub _ _ (B.second full l).final)).le
    change ((V).tests a).deficit x l ((L.step (B.pick l)).rate x) + _ + _ ≤ _
    rw [defeq]
    exact le_rfl
  intro h
  cases he : a l with
  | on => exact (h (mem_filter.mpr ⟨mem_univ _,he⟩)).elim
  | offLeft =>
    refine ⟨?_,hi,off_left B full pass a l he⟩
    change (κ) ((D).fixedOf l (a l)) ≤ _
    rw [he]
    change (κ) ((P).b (B.pick l)) ≤ _
    rw [(rotated W (B.mem l)).2.2.1]
    exact hr
  | offRight =>
    refine ⟨?_,hi,off_right B full pass a l he⟩
    change (κ) ((D).fixedOf l (a l)) ≤ _
    rw [he]
    change (κ) ((P).alt (B.pick l)) ≤ _
    rw [(rotated W (B.mem l)).2.2.2]
    exact hb
end Reservations.Assembly.Discount.Cutoff.Rotation
#print axioms Reservations.Assembly.Discount.Cutoff.Rotation.limits
