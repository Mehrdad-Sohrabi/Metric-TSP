import Reservations.CloudJointPay
import Reservations.CloudCycleCuts
import Reservations.CloudKruskalDirected
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A family of positive charges on regular pairs. The two applications
of this interface only differ in the prefix and the choice of member. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff Triangle
set_option maxHeartbeats 2100000
set_option maxRecDepth 8700
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {S A : Finset (Fin L.m)} {pay : Fin L.m → ℝ}

structure Quoted (W : Realized L T) (pay : Fin L.m → ℝ) (S : Finset (Fin L.m)) : Prop where
  positive : ∀ i ∈ S, 0 < pay i
  tight : ∀ i ∈ S, Mate.Tight W pay i
  regular : ∀ i ∈ S, Regular L i
  separate : ∀ i ∈ S, ∀ X : L.Anchor i (L.U i) (anchorMass L i),
    ∀ Y : L.Anchor i (L.V i) (anchorMass L i), X.A ≠ Y.A

namespace Quoted
variable (H : Quoted W pay S)
include H in
theorem sub (incl : A ⊆ S) : Quoted W pay A :=
  ⟨fun i h => H.positive i (incl h),fun i h => H.tight i (incl h),
    fun i h => H.regular i (incl h),fun i h => H.separate i (incl h)⟩

include H in
theorem far : ∀ i ∈ S, farClass L i := fun i hi => (H.tight i hi).1.far

def batch : Batch W := ⟨S,H.far⟩
variable (full : ∀ R, (L.localPlan R).Full)

theorem apart (l : Fin H.batch.sites.card) :
    (H.batch.first full l).A ≠ (H.batch.second full l).A :=
  H.separate _ (H.batch.mem l) _ _

theorem ends (sub : A ⊆ S) : ∀ i ∈ A, EndsAt L i (H.batch.ext full i) := by
  intro i hi
  have includeSite : i ∈ H.batch.sites := sub hi
  rw [← H.batch.image] at includeSite
  obtain ⟨l,_,rfl⟩ := mem_image.mp includeSite
  exact ⟨H.batch.first full l,H.batch.second full l,H.batch.ends full l⟩

include H in
theorem settled_fee (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (stay : ∀ i ∈ S, Stayed L i) (F : Finset (Fin L.m)) (i) (hi : i ∈ S)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i)) :
    pay i ≤ 2.68 * (L.adjustedUnit i * (0.025 - (Orient.loss L F i +
        L.contactPremium i (L.U i) X.A + L.contactPremium i (L.V i) Y.A))) := by
  rw [Orient.loss]
  split
  · exact charge_right_rate hc hT (H.tight i hi) le_rfl X Y
      (fun _ h => stay i hi (mem_union_right _ h))
  exact charge_left_rate hc hT (H.tight i hi) le_rfl X Y
    (fun _ h => stay i hi (mem_union_left _ h))

end Quoted
end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.settled_fee
