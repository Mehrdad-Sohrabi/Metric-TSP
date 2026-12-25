import Reservations.SiteConnectorClass
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Actual connector premises from the net assignment classification

For primary sites, all final neighbours of either endpoint belong to the
principal component. Decompose d_i into the two member deficits and D′.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Incidence Discount
set_option maxHeartbeats 1600000
set_option maxRecDepth 4300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (i : Fin L.m)

theorem rate_trial : (L.step i).rate x = (L.trial i).z := by
  rw [Incidence.Trial.z,(L.trial_eq i).1,(L.trial_eq i).2]; rfl

theorem final_member_labels {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    ∑ e ∈ L.finalLabels i U, x e =
      ∑ A ∈ L.finalContactsAt i U, (L.site i).link U A := by
  have sub (A) (h : A ∈ L.finalContactsAt i U) : A ∈ (L.step i).rest :=
    (L.localPlan _).after _ (L.in_plan i) (mem_filter.mp h).2
  rw [finalLabels,sum_biUnion (fun A hA B hB hne => contact_apart hu (sub A hA) (sub B hB) hne)]
  exact sum_congr rfl (fun A hA => contact_mass hu (sub A hA))

theorem primary_labels {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) (hp : L.Principal i) :
    ∑ e ∈ L.finalLabels i U, x e =
      ∑ A ∈ (L.localPlan (L.site i)).final, (L.site i).link U A := by
  rw [final_member_labels L i hu]
  apply sum_subset (fun _ h => (mem_filter.mp h).2)
  intro A hA hn
  apply (L.site i).link_zero
  intro h
  have ha := (L.localPlan _).after _ (L.in_plan i) hA
  exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨(L.avail i).single hp ha hu h.symm,h⟩,hA⟩)

def partnerDeficit :=
  cutSum x (L.step i).V - (L.step i).z x - L.outsideW i -
    ∑ e ∈ L.finalLabels i (L.step i).V, x e

theorem partner_nonneg : 0 ≤ partnerDeficit L i := by
  rw [partnerDeficit,final_member_labels L i (mem_insert_of_mem (mem_singleton_self _))]
  exact sub_nonneg.mpr ((sum_le_sum_of_subset_of_nonneg (L.final_sub i _)
    (fun A _ _ => (L.site i).link_nn hx _ A)).trans (L.capacityW hx i))

theorem deficit_parts (hp : L.Principal i) :
    L.memberDeficit i + partnerDeficit L i + mateDifference x (L.step i) =
      (L.localPlan (L.site i)).deficit (L.step i) := by
  have hU : (L.step i).U ∈ (L.step i).ends := mem_insert_self ..
  have hV : (L.step i).V ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have hp' : (L.step i).increase (L.site i) = 0 := hp
  have hz : (L.step i).z x = 1 - (L.trial i).z - (L.trial i).b := by
    rw [← (L.trial_eq i).1,Incidence.Trial.z]; ring
  rw [← L.deficit_eq i,partnerDeficit,primary_labels L i hU hp,primary_labels L i hV hp,
    deficit,ite_eq_left hp',finalMass,outsideW_eq,rate_trial,hz]
  simp only [Bands.Region.load,sum_add_distrib]
  change _ = (2*(1+(L.trial i).z)+(cutSum x (L.step i).U-2)+(cutSum x (L.step i).V-2)) +
    2*0 - _
  ring

theorem deficit_control (hp : L.Principal i) :
    L.memberDeficit i + mateDifference x (L.step i) ≤ (L.localPlan (L.site i)).deficit (L.step i) ∧
    partnerDeficit L i + mateDifference x (L.step i) ≤ (L.localPlan (L.site i)).deficit (L.step i) := by
  constructor <;> linarith only [deficit_parts L i hp,partner_nonneg L i,L.memberDeficit_nonneg hx i]

theorem connector_inputs (hi : connectorClass L i) :
    L.ConnectorClass i ∧ L.ConnectorClassW i ∧ L.AnchorClassW i ∧
    partnerDeficit L i ≤ 0.145 ∧ 0 ≤ L.orientGap i ∧ L.orientGap i ≤ (L.step i).rate x := by
  obtain ⟨_,hn,hdef,_,hW,hE,_⟩ := hi
  obtain ⟨hp,_,hZ⟩ := direct_off L hn
  have hgap := (L.localPlan _).mateDifference_nn (L.in_plan i)
  have hge : L.orientGap i = mateDifference x (L.step i) := by
    rw [orientGap,outsideW_eq,(L.trial_eq i).2]; ring
  have hz : (L.step i).rate x ≤ (Column.f:ℝ)+0.0044 := by
    rw [rate_trial]
    rw [Sites.z₁,Rat.cast_add,show ((0.0044:ℚ):ℝ) = 0.0044 by norm_num] at hZ
    exact hZ.le
  have hb : (L.step i).b x ≤ 0.063 := by rw [← (L.trial_eq i).2]; linarith only [hW,outsideW_eq L i,hgap]
  have hl : (Column.f:ℝ) ≤ (L.step i).rate x := by rw [rate_trial]; exact (L.valid i).2.2.2
  obtain ⟨hU,hV⟩ := deficit_control L i hp
  refine ⟨⟨hl,hz,(le_max_left _ _).trans hE.le,by linarith only [hU,hdef,hgap],hb⟩,
    ⟨hW.le⟩,L.anchorClassW_of_paper hz ((le_max_right _ _).trans hE.le)
      (hgap.trans_eq hge.symm),by linarith only [hV,hdef,hgap],hgap.trans_eq hge.symm,?_⟩
  rw [orientGap]
  have hf : 0.063 ≤ (Column.f:ℝ) := by norm_num [Column.f]
  have hb₀ := (L.valid i).2.1
  rw [(L.trial_eq i).2] at hb₀
  linarith only [hW,hf,hl,hb₀]
end Reservations.Assembly
