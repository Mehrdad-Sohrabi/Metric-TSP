import Reservations.SpokeAdvanceOrientTour
import Reservations.SpokeAdvanceMatchedPayment
import Reservations.SpokeAdvanceMatePrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! A matching may contain both orientations, using the same 2.51
multiplier even where the second end is reserved. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Orient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 6400
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}


open Route Bypass Matching Bands.Region.Schedule
variable {a b : Fin L.m → Fin (n+1)} {edge : Fin L.m → Label (n+1)}
  {S : Finset (Fin L.m)} {pay : Fin L.m → ℝ}


def left (L : d.Schedules hx) (i : Fin L.m) : Prop :=
  ∃ Z, Ready L i 0.025 Z

def right (L : d.Schedules hx) (i : Fin L.m) : Prop :=
  ∃ Z, Rotation.RightReady L i 0.025 Z

def possible (L : d.Schedules hx) (i : Fin L.m) : Prop :=
  left L i ∨ right L i

def swaps (L : d.Schedules hx) (S : Finset (Fin L.m)) : Finset (Fin L.m) :=
  S.filter fun i => ¬ left L i

theorem scene (p : possible L i) : Scene L i 0.025 (chamber L 0.025 i) := by
  rcases p with le|⟨Z,r⟩
  · exact from_left le
  obtain ⟨X,Y,ex,ey,ne,_⟩ := r.pieces
  exact at_chamber ⟨Z,r.plain,X,Y,ex,ey,ne⟩

section Physical
variable (P : Matching.Physical W S 0.025 a b edge)
    (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
    (pr : ∀ i ∈ S, Mate.Tight W pay i)
    (ready : ∀ i ∈ S, possible L i)
local notation "Q" => P.selection
local notation "F" => swaps L S
local notation "D" => layout (Q) full (F)

include hT ready in
theorem stable : (D).StableLabels := by
  intro j
  let i := (Q).pick j
  have hi : i ∈ S := (Q).mem j
  by_cases r : i ∈ (F)
  · obtain ⟨_,R⟩ := (ready _ hi).resolve_left (mem_filter.mp r).2
    obtain ⟨_,Y,_,_,_,all⟩ := R.pieces
    have y : ∀ A ∈ L.finalContactsAt i (L.V i), A ⊆ component (kept W S 0.025) (b i) := by
      intro A hA
      rw [(P.wire _ hi).second Y,←all A hA]
      exact part_contains (window _ _ P.active.band) (mem_filter.mp hA).2
    have hv := P.active.member_joined W hT hi
      (show L.V i ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _))
    have link : (D).reserveOn j = (Q).rightLink full j := if_pos r
    have labels : (D).S j .on = L.finalLabels i (L.V i) := by
      change (if i ∈ (F) then Rotation.allow (Q) j else (Q).allow j) .on = _
      rw [if_pos r]
      rfl
    refine ⟨L.V i,component (kept W S 0.025) (b i),
      joined_mono hv (P.retained_base full),joined_mono (Route.joined _ _) (P.retained_base full),
      ?_,?_⟩
    · rw [link]
      exact anchor_to ((Q).second full j) ((P.wire _ hi).mate _)
    intro f hf
    rw [labels] at hf
    obtain ⟨A,hA,hf⟩ := mem_biUnion.mp hf
    obtain ⟨u,hu,v,hv,eq⟩ := (mem_filter.mp (mem_inter.mp hf).1).2
    exact ⟨u,hu,v,y _ hA hv,eq⟩
  have le : left L i := by_contra fun h => r (mem_filter.mpr ⟨hi,h⟩)
  have y := P.left_contacts hi le
  have hu := P.active.member_joined W hT hi
    (show L.U i ∈ (L.step i).ends from mem_insert_self ..)
  have link : (D).reserveOn j = (Q).leftLink full j := if_neg r
  have labels : (D).S j .on = L.finalLabels i (L.U i) := by
    change (if i ∈ (F) then Rotation.allow (Q) j else (Q).allow j) .on = _
    rw [if_neg r]
    rfl
  refine ⟨L.U i,component (kept W S 0.025) (a i),
    joined_mono hu (P.retained_base full),joined_mono (Route.joined _ _) (P.retained_base full),
    ?_,?_⟩
  · rw [link]
    exact anchor_to ((Q).first full j) ((P.wire _ hi).main _)
  intro f hf
  rw [labels] at hf
  exact final_links y hf

include hT pr in
theorem price (hc : IsMetric c) (j : Fin (Q).sites.card) :
    pay ((Q).pick j) ≤ 2.51 * (rates (Q) full (F)).gain j := by
  let i := (Q).pick j
  have hi : i ∈ S := (Q).mem j
  obtain ⟨X,Y,ex,ey,_⟩ := (P.active.ready i hi).pieces
  have cost := top_costs (P.active.good i hi) (full _) X Y (ex.trans ey.symm)
  have costEdge := (P.location hi).2
  let hu := (Q).first full j
  let hv := (Q).second full j
  by_cases r : i ∈ (F)
  · have bound := Mate.reversed hc hT (pr _ hi) cost.2 costEdge hu hv
    change pay i ≤ 2.51 * (L.adjustedUnit i * (premiumCap L i (edge i) -
      (loss L (F) i + anchorFee L i (if i ∈ (F) then (Q).leftLink full j else (Q).rightLink full j) +
      anchorFee L i (if i ∈ (F) then (Q).rightLink full j else (Q).leftLink full j))))
    rw [loss,if_pos r,if_pos r,if_pos r]
    exact bound
  have bound := Bypass.physical hc hT (pr _ hi).1 cost.1 costEdge hu hv
  have le : pay i ≤ 2.51 * (rates (Q) full (F)).gain j := by
    change pay i ≤ 2.51 * (L.adjustedUnit i * (premiumCap L i (edge i) -
      (loss L (F) i + anchorFee L i (if i ∈ (F) then (Q).leftLink full j else (Q).rightLink full j) +
      anchorFee L i (if i ∈ (F) then (Q).rightLink full j else (Q).leftLink full j))))
    rw [loss,if_neg r,if_neg r,if_neg r]
    exact bound
  exact le

end Physical

theorem paid (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (pr : ∀ i ∈ S, Mate.Tight W pay i)
    (ready : ∀ i ∈ S, possible L i)
    (separate : (S : Set (Fin L.m)).PairwiseDisjoint (sockets L 0.025)) :
    (∑ i ∈ S, pay i) ≤ 2.51 * tourRoom W := by
  have R : Active L S 0.025 :=
    ⟨by constructor <;> norm_num,fun _ hi => (pr _ hi).1.far,fun _ hi => scene (ready _ hi)⟩
  obtain ⟨a,b,edge,wires,pick⟩ := R.supply W hT full separate
  let P : Matching.Physical W S 0.025 a b edge := ⟨R,wires,pick⟩
  let Q := P.selection
  have eq : (∑ i ∈ S, pay i) = ∑ j, pay (Q.pick j) := by
    change (∑ i ∈ Q.sites, pay i) = _
    conv_lhs => rw [← Q.image]
    exact sum_image Q.reverse.injective.injOn
  have gain := financed Q full (swaps L S) (P.cut full hT) (filter_subset _ _)
    (stable P full hT ready) hn hc unit
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left gain (by norm_num : (0:ℝ) ≤ 2.51))
  rw [mul_sum]
  exact sum_le_sum fun j _ => price P full hT pr hc j

end Reservations.Assembly.Discount.Cutoff.Orient
#print axioms Reservations.Assembly.Discount.Cutoff.Orient.paid
