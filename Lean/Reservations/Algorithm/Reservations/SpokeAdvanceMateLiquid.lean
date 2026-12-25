import Reservations.SpokeAdvanceMatePrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! The rejoined top component contains every contact, hence no
charge on this pair was allocated to an earlier request. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Mate
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Bands.Region.Schedule Bypass
open Bands
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {A B U V : Piece (n+1)} {t : ℝ} {e : Label (n+1)}
variable {pay : Fin L.m → ℝ} {F G : Labels (n+1)}


theorem unallocated (hp : L.Principal i)
    (a : AllIn L i t (L.U i) A) (b : AllIn L i t (L.V i) B) :
    (L.localPlan (L.site i)).allocated (L.step i) = 0 := by
  let Q := L.localPlan (L.site i)
  have part_zero (s : Bands.Region.Step (n+1)) (hs : s ∈ Q.steps)
      (D : Piece (n+1)) (hd : D ∈ s.ends) : Q.part s (L.step i) D = 0 := by
    rw [Bands.Region.Schedule.part]
    split
    · rename_i le
      have rest : D ∈ (L.step i).rest := le (Bands.Region.Step.ends_sub (Q.selected s hs).toAvailable hd)
      have off : D ∉ Q.final := fun h => disjoint_left.mp Q.final_disjoint h
        (mem_biUnion.mpr ⟨s,hs,hd⟩)
      have zero (U X : Piece (n+1)) (hu : U ∈ (L.step i).ends) (own : AllIn L i t U X) :
          (L.site i).link U D = 0 := by
        apply (L.site i).link_zero
        intro edge
        exact off (own D (mem_filter.mpr ⟨(L.avail i).single hp rest hu edge.symm,edge⟩)).1
      rw [Bands.Region.load,zero _ _ (mem_insert_self ..) a,
        zero _ _ (mem_insert_of_mem (mem_singleton_self _)) b,zero_add,mul_zero]
    rfl
  change Q.allocated (L.step i) = 0
  unfold Bands.Region.Schedule.allocated
  refine sum_eq_zero fun s hs => ?_
  rw [part_zero s hs _ (mem_insert_self ..),
    part_zero s hs _ (mem_insert_of_mem (mem_singleton_self _)),zero_add]

theorem receipt (hi : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i (L.U i) (anchorMass L i))
    (Y : L.Anchor i (L.V i) (anchorMass L i))
    (eq : Cutoff.part L (Route.top L i) X.A = Cutoff.part L (Route.top L i) Y.A) :
    1.88 * (L.memberDeficit i + partnerDeficit L i) +
      1.265 * mateDifference x (L.step i) ≤ connectorFund L i := by
  have hp := (direct_off L hi.1.2.1).1
  obtain ⟨a,b⟩ := coincidence X Y hi full (Route.top_band L i) eq
  have h1 := Grid.sc_le (by decide +kernel : 188/100 ≤ Column.d)
  have h2 := Grid.sc_le (by decide +kernel : 1265/1000 ≤ Column.d - (126/100)*Column.gamma)
  push_cast at h1 h2
  rw [connectorFund,unallocated hp a b,← deficit_parts L i hp]
  linarith only [mul_le_mul_of_nonneg_right h1
    (add_nonneg (L.memberDeficit_nonneg hx i) (partner_nonneg L i)),
      mul_le_mul_of_nonneg_right h2 ((L.localPlan _).mateDifference_nn (L.in_plan i))]

theorem common (hi : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i (L.U i) (anchorMass L i))
    (Y : L.Anchor i (L.V i) (anchorMass L i))
    (eq : Cutoff.part L (Route.top L i) X.A = Cutoff.part L (Route.top L i) Y.A) :
    farRemainder L i ≤ 0.062563 - 4.48 * L.memberDeficit i ∧
    farRemainder L i ≤ 0.062563 - 4.48 * partnerDeficit L i -
      1.265 * mateDifference x (L.step i) := by
  have h := receipt hi full X Y eq
  obtain ⟨a,b⟩ := top_costs hi full X Y eq
  rw [farRemainder]
  constructor <;> linarith only [h,a,b,(L.valid i).2.1,(L.valid i).2.2.2,
      savingPair_nonneg L i,Paths.Global.improvement_nn L i,
      L.memberDeficit_nonneg hx i,partner_nonneg L i,
      (L.localPlan _).mateDifference_nn (L.in_plan i)]

end Reservations.Assembly.Discount.Cutoff.Mate
#print axioms Reservations.Assembly.Discount.Cutoff.Mate.common
