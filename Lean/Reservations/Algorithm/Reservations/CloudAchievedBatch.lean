import Reservations.CloudJointPay
import Reservations.CloudAchievedCash
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A bound for the cost of any consistent replay of a batch. It
depends only on the request list and the original records. The test
does not need to recover the choice used in an existence proof. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch.Network
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Manuscript.Sparse.Shore
open Column
set_option maxHeartbeats 2500000
set_option maxRecDepth 9200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full} {h : ℝ}
  {pay : Fin L.m → ℝ} (N : B.Network full h)


def priceCap (W : Realized L T) (p : ℝ) : ℝ :=
  W.plan.oldPrice x (Windows.clipped d) +
    (∑ i, if L.Principal i then 0 else W.balance i + W.unspent i) + 1/2 - p/2.68

def replayPrice (hT : Bands.Greedy L.priorityKey T) (a : Fin B.sites.card → Action) : ℝ :=
  let R := B.rates full (N.side (B.active a)) h
  ((N.play hT).certified a).orders.benchmark x (Windows.clipped d) R +
    1/2 - ∑ i, R.gain i

theorem replay_price (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (a : Fin B.sites.card → Action)
    (fee : ∀ A ⊆ B.sites, ∀ i ∈ B.sites, ∀ X : L.Anchor i (L.U i) (anchorMass L i),
      ∀ Y : L.Anchor i (L.V i) (anchorMass L i),
      pay i ≤ 2.68 * (L.adjustedUnit i * (h - (Orient.loss L (N.side A) i +
        L.contactPremium i (L.U i) X.A + L.contactPremium i (L.V i) Y.A)))) :
    N.replayPrice hT a ≤ priceCap W (∑ i ∈ B.sites, pay i) := by
  have valid := B.valid full N.apart a
  have paid := W.omit_payment hT N.hh valid (N.order _ (B.active_sub a)) hc
  have upper := (N.play hT).benchmark a h (N.side (B.active a)) hT hc valid
    (W.omit_sub _ _ _ _) paid
  have gain : (∑ i ∈ B.sites, pay i) ≤
      2.68 * ∑ i, (B.rates full (N.side (B.active a)) h).gain i := by
    have eq : (∑ i ∈ B.sites, pay i) = ∑ j, pay (B.pick j) :=
      (congrArg (fun S => ∑ i ∈ S, pay i) B.image.symm).trans
        (sum_image B.reverse.injective.injOn)
    rw [eq]
    rw [mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [B.gain]
    exact fee _ (B.active_sub a) _ (B.mem l) (B.first full l) (B.second full l)
  
  unfold priceCap replayPrice
  dsimp only
  exact sub_le_sub (add_le_add upper le_rfl) ((div_le_iff₀ (by norm_num : (0:ℝ) < 2.68)).mpr (by rwa [mul_comm]))

theorem replay_tour (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (a : Fin B.sites.card → Action)
    (dec : ((N.play hT).certified a).orders.decisions ((N.play hT).certified a).kept) :
    TourAt c (N.replayPrice hT a) :=
  ((N.play hT).certified a).tour (d:=Windows.clipped d) (by omega) hc hx unit
    (fun e => d.adjusted_ge (c e)) (B.rates full (N.side (B.active a)) h)
    ((N.play hT).limits a h N.hh _ (N.agree a)) dec

theorem price_bound (W : Realized L T) (p : ℝ) (bad : uniform ≤ priceCap W p) :
    p ≤ 2.68 * (targetRoom W +
      ∑ i, if L.Principal i then 0 else W.balance i + W.unspent i) := by
  unfold priceCap at bad
  unfold targetRoom
  rw [mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ) < 2.68)]
  linarith only [bad]

end Reservations.Assembly.Discount.Cutoff.Batch.Network
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Network.replay_price
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Network.replay_tour
