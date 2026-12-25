import Reservations.CloudJointFlex
import Reservations.SpokeAdvanceOrientBranch
import Reservations.SiteNextLimits
import Reservations.SiteNextPremium
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The loss of an active connector uses the orientation of this
realization. The inactive tests always see the original orientation. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}

section Rates
variable (B : Batch W) (full : ∀ R, (L.localPlan R).Full) (F : Finset (Fin L.m))
local notation "D" => B.layout full F
local notation "κ" => Windows.clipped d

def rates (h : ℝ) : Terms B.sites.card :=
  ⟨fun l => L.adjustedUnit (B.pick l), fun l => (L.step (B.pick l)).rate x,
   fun _ => h,
   fun l => Orient.loss L F (B.pick l) + anchorFee L (B.pick l) ((D).keepOn l) +
     anchorFee L (B.pick l) ((D).reserveOn l)⟩

theorem gain_links (h : ℝ) (l : Fin B.sites.card) :
    (B.rates full F h).gain l = L.adjustedUnit (B.pick l) *
      (h - (Orient.loss L F (B.pick l) + anchorFee L (B.pick l) (B.leftLink full l) +
        anchorFee L (B.pick l) (B.rightLink full l))) := by
  by_cases t : B.pick l ∈ F
  · simp only [Terms.gain,rates,layout,ite_eq_left t]
  simp only [Terms.gain,rates,layout,ite_eq_right t]
  ring

theorem gain (h : ℝ) (l : Fin B.sites.card) :
    (B.rates full F h).gain l = L.adjustedUnit (B.pick l) *
      (h - (Orient.loss L F (B.pick l) +
        L.contactPremium (B.pick l) (L.U (B.pick l)) (B.first full l).A +
        L.contactPremium (B.pick l) (L.V (B.pick l)) (B.second full l).A)) := by
  rw [gain_links,leftLink,rightLink,fee_at_anchor,fee_at_anchor]
  rfl

theorem clip (l : Fin B.sites.card) :
    (κ) ((D).keepOn l) = L.adjustedUnit (B.pick l) *
      (1 + anchorFee L (B.pick l) ((D).keepOn l)) ∧
    (κ) ((D).reserveOn l) = L.adjustedUnit (B.pick l) *
      (1 + anchorFee L (B.pick l) ((D).reserveOn l)) := by
  have u := Routed.clip_contact (mem_insert_self ..) (L.final_sub _ _ (B.first full l).final)
  have v := Routed.clip_contact (mem_insert_of_mem (mem_singleton_self _))
    (L.final_sub _ _ (B.second full l).final)
  by_cases h : B.pick l ∈ F
  · simp only [layout,ite_eq_left h]
    exact ⟨u,v⟩
  simp only [layout,ite_eq_right h]
  exact ⟨v,u⟩
end Rates

namespace Flexible
variable {B : Batch W} {full : ∀ R, (L.localPlan R).Full}
  {lev : Fin L.m → ℕ} {ext : Fin L.m → Label (n+1)}
  (V : B.Flexible full lev ext) (a : Fin B.sites.card → Action)
local notation "P" => Rotation.plan W (V.flip a)
local notation "D" => B.layout full (V.flip a)
local notation "κ" => Windows.clipped d
local notation "C" => V.certified a

theorem on_eq (l : Fin B.sites.card) (hon : a l = .on) :
    (C).tests.S l ⊆ cutEdges ((C).tests.U l) ∧
    (C).tests.deficit x l ((L.step (B.pick l)).rate x) = Orient.loss L (V.flip a) (B.pick l) := by
  have hU : (C).tests.U l = (P).U (B.pick l) := by
    change (D).tested l (a l) = _
    rw [hon]
    rfl
  have hS : (C).tests.S l = (D).S l .on := by
    change (D).S l (a l) = _
    rw [hon]
  rw [Ranked.deficit,hU,hS]
  by_cases h : B.pick l ∈ V.flip a
  · rw [(Rotation.rotated W h).1,Orient.loss,ite_eq_left h]
    have hs : (D).S l .on = L.finalLabels (B.pick l) (L.V (B.pick l)) := by
      simp only [layout,ite_eq_left h]; rfl
    rw [hs,Rotation.shortfall_eq]
    exact ⟨(Rotation.final_subset L _).trans (between_sub_cut (L.principal_disjoint_V _)),rfl⟩
  rw [(Orient.unchanged W h).1,Orient.loss,ite_eq_right h]
  have hs : (D).S l .on = L.finalLabels (B.pick l) (L.U (B.pick l)) := by
    simp only [layout,ite_eq_right h]; rfl
  rw [hs]
  exact ⟨(L.finalLabels_sub _).trans (between_sub_cut (L.principal_disjoint_U _)),L.deficit_eq _⟩

theorem limits_chosen (h : ℝ) (hh : h ∈ Set.Ioc (0:ℝ) 0.07204) (l : Fin B.sites.card) :
    (C).orders.Limits x (κ) (B.rates full (V.flip a) h) l := by
  have good := (B.inc _ (B.mem l)).1
  have hu := (connector_inputs L _ good).1
  obtain ⟨nonneg,small⟩ := Orient.loss_bound (V.flip a) good
  obtain ⟨lo,hi,hb,hr⟩ := W.limits_prices (B.pick l)
  have cap : h ≤ Bands.ratio := hh.2.trans (by norm_num [Bands.ratio,Column.ds,Column.rho,Column.u])
  refine ⟨hu.rate_low,hu.rate_high,(L.adjustedUnit_pos _).le,lo,cap,?_,?_,?_⟩
  · exact add_nonneg (add_nonneg nonneg (surcharge_nn ..)) (surcharge_nn ..)
  · intro active
    have he : a l = .on := (mem_filter.mp active).2
    obtain ⟨sub,defeq⟩ := V.on_eq a l he
    refine ⟨sub,defeq.trans_le small,anchorFee L (B.pick l) ((D).keepOn l),
      anchorFee L (B.pick l) ((D).reserveOn l),surcharge_nn ..,?_,?_,?_⟩
    · change (κ) ((D).fixedOf l (a l)) ≤ _
      rw [he]
      exact (B.clip full (V.flip a) l).1.le
    · change (κ) ((D).reserved l (a l)) ≤ _
      rw [he]
      exact (B.clip full (V.flip a) l).2.le
    change (C).tests.deficit x l ((L.step (B.pick l)).rate x) + _ + _ ≤ _
    rw [defeq]
    exact le_rfl
  intro off
  have r : B.pick l ∉ V.flip a :=
    V.inactive (fun he => off (mem_filter.mpr ⟨mem_univ _,he⟩))
  obtain ⟨u,v,s,t⟩ := Orient.unchanged W r
  cases he : a l with
  | on => exact (off (mem_filter.mpr ⟨mem_univ _,he⟩)).elim
  | offLeft =>
    refine ⟨?_,hi,Ranked.forbidden_le (C).tests hu l ?_ ?_⟩
    · change (κ) ((D).fixedOf l (a l)) ≤ _
      rw [he]
      change (κ) ((P).b (B.pick l)) ≤ _
      rw [s]
      exact hb
    · change (D).tested l (a l) = _
      rw [he]
      exact u
    change (D).S l (a l) = _
    simp only [he,layout,ite_eq_right r]; rfl
  | offRight =>
    refine ⟨?_,hi,Ranked.forbiddenW_le (C).tests (connector_inputs L _ good).2.1 l ?_ ?_⟩
    · change (κ) ((D).fixedOf l (a l)) ≤ _
      rw [he]
      change (κ) ((P).alt (B.pick l)) ≤ _
      rw [t]
      exact hr
    · change (D).tested l (a l) = _
      rw [he]
      exact v
    change (D).S l (a l) = _
    simp only [he,layout,ite_eq_right r]; rfl


/-- Only the orientation at an active site enters the deficit test. -/
theorem limits (h : ℝ) (hh : h ∈ Set.Ioc (0:ℝ) 0.07204) (F : Finset (Fin L.m))
    (agrees : ∀ i ∈ B.active a, i ∈ F ↔ i ∈ V.flip a) (l : Fin B.sites.card) :
    (C).orders.Limits x (κ) (B.rates full F h) l := by
  have chosen := V.limits_chosen a h hh l
  refine ⟨chosen.low,chosen.high,chosen.pos,chosen.price,chosen.band,?_,?_,chosen.off⟩
  · have nn := (Orient.loss_bound F (B.inc _ (B.mem l)).1).1
    exact add_nonneg (add_nonneg nn (surcharge_nn ..)) (surcharge_nn ..)
  intro active
  have same := agrees (B.pick l) (mem_image_of_mem B.pick active)
  have eq : (B.rates full F h).loss l = (B.rates full (V.flip a) h).loss l := by
    simp only [rates,Orient.loss,layout,same]
  rw [eq]
  exact chosen.on active

end Flexible
end Reservations.Assembly.Discount.Cutoff.Batch
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Flexible.limits
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.gain
