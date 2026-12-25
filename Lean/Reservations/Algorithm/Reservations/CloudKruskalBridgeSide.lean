import Reservations.CloudKruskalBridge
import Reservations.CloudKruskalBridgePrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Static orientations for the non-repeating rows. The tested side has all its final contacts in its own top component. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly Discount.Cutoff Spokes
open Bands.Region.Schedule Grid Triangle Route
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i : Fin L.m} {U V : Piece (n+1)}
  {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ} {e : Label (n+1)}


def bridge_side (L : d.Schedules hx) (i : Fin L.m) : Prop :=
  ¬ L.contactsAt i (L.U i) ⊆ (L.localPlan (L.site i)).final ∧
  (L.contactsAt i (L.V i) ⊆ (L.localPlan (L.site i)).final ∨
    partnerDeficit L i ≤ L.memberDeficit i)

theorem bridge_charge (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Mate.Tight W pay i) (pos : 0 < pay i) (miss : ¬Stayed L i)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i)) :
    pay i ≤ 2.68 * (L.adjustedUnit i * (0.07204 -
      ((if bridge_side L i then Rotation.shortfall L i else L.memberDeficit i) +
        L.contactPremium i (L.U i) X.A + L.contactPremium i (L.V i) Y.A))) := by
  by_cases side : bridge_side L i
  · rw [ite_eq_left side]
    rcases side.2 with ready|sm
    · exact charge_right_rate hc hT pr (by norm_num) X Y ready
    exact charge_right_min hc hT pr pos X Y sm
  rw [ite_eq_right side]
  by_cases ready : L.contactsAt i (L.U i) ⊆ (L.localPlan (L.site i)).final
  · exact charge_left_rate hc hT pr (by norm_num) X Y ready
  exact charge_left_min hc hT pr pos X Y (le_of_not_ge (fun le => side ⟨ready,.inr le⟩))

private theorem own_component (hT : Bands.Greedy L.priorityKey T)
    (B : L.Anchor i U (anchorMass L i))
    (own : Bypass.Own L i (Route.top L i) U B.A) :
    ∃ Z : Piece (n+1), (∀ x ∈ Z, ∀ y ∈ Z,
      (edgeGraph (T ∩ L.lowPrefix (d.s ((L.site i).level+1)))).Reachable x y) ∧
      ∀ C ∈ L.finalContactsAt i U, C ⊆ Z := by
  have w := top_band L i
  refine ⟨part L (Route.top L i) B.A,?_,?_⟩
  · have piece := (final_cell (mem_filter.mp B.final).2).1
    obtain ⟨u,hu⟩ := piece.nonempty
    rw [part_eq w (i:=i) rfl piece hu]
    intro a ha b hb
    rw [hT.prefix_reach _ (L.lowPrefix_down (d.positive _))]
    exact (spanAt_mem.mp ha).symm.trans (spanAt_mem.mp hb)
  intro C hC a ha
  rw [←own C hC,part_eq w (i:=i) rfl (final_cell (mem_filter.mp hC).2).1 ha]
  exact spanAt_mem.mpr (.refl _)

theorem bridge_component (hT : Bands.Greedy L.priorityKey T) (far : farClass L i)
    (full : (L.localPlan (L.site i)).Full) (X : L.Anchor i (L.U i) (anchorMass L i))
    (Y : L.Anchor i (L.V i) (anchorMass L i))
    (regular : ¬Exceptional L i (finalKey L (L.site i))) (miss : ¬Stayed L i) :
    ∃ Z : Piece (n+1), (∀ x ∈ Z, ∀ y ∈ Z,
      (edgeGraph (T ∩ L.lowPrefix (d.s ((L.site i).level+1)))).Reachable x y) ∧
      ∀ C ∈ L.finalContactsAt i (if bridge_side L i then L.V i else L.U i), C ⊆ Z := by
  by_cases side : bridge_side L i
  · rw [ite_eq_left side]
    exact own_component hT Y (bridge_own_right hT far full X Y regular side.1)
  rw [ite_eq_right side]
  apply own_component hT X
  apply bridge_own_left hT far full X Y regular
  intro ready
  exact side ⟨fun yes => miss (union_subset yes ready),.inl ready⟩

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.bridge_charge
#print axioms Reservations.Manuscript.Sparse.Shore.bridge_component
