import Reservations.CloudJointNetwork
import Reservations.CloudWallBatchFinance
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Financing the chosen network. An inactive entry is priced in
any orientation, since its reservation saves the full premium. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch.Network
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Manuscript.Sparse.Shore
set_option maxHeartbeats 2500000
set_option maxRecDepth 9200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full} {h : ℝ}
  {pay : Fin L.m → ℝ} (N : B.Network full h)

theorem pays (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (fee : ∀ A ⊆ B.sites, ∀ i ∈ B.sites, ∀ X : L.Anchor i (L.U i) (anchorMass L i),
      ∀ Y : L.Anchor i (L.V i) (anchorMass L i),
      pay i ≤ 2.68 * (L.adjustedUnit i * (h - (Orient.loss L (N.side A) i +
        L.contactPremium i (L.U i) X.A + L.contactPremium i (L.V i) Y.A)))) :
    (∑ i ∈ B.sites, pay i) ≤ 2.68 * connectorRoom W := by
  obtain ⟨a,dec⟩ := (N.play hT).commit
  have valid := B.valid full N.apart a
  have paid := W.omit_payment hT N.hh valid (N.order _ (B.active_sub a)) hc
  have gain := (N.play hT).financed a h N.hh (N.side (B.active a)) (N.agree a) hT hc hn unit
    valid (W.omit_sub _ _ _ _) paid dec
  have eq : (∑ i ∈ B.sites, pay i) = ∑ j, pay (B.pick j) :=
    (congrArg (fun S => ∑ i ∈ S, pay i) B.image.symm).trans
      (sum_image B.reverse.injective.injOn)
  rw [eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left gain (by norm_num : (0:ℝ) ≤ 2.68))
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [B.gain]
  exact fee _ (B.active_sub a) _ (B.mem l) (B.first full l) (B.second full l)

end Reservations.Assembly.Discount.Cutoff.Batch.Network
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Network.pays
