import Reservations.JointLabels
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Combining the three contributions to the fixed credit
The first loss in the cover proof pays for ordinary middle links and
the unfilled part of each chosen site edge. The second pays for
reserved pairs and the premium on that edge's interval labels.
-/
noncomputable section
namespace Reservations.Assembly
open TSPGap Finset Classical RecursiveTSP Column Grid Laminar Bands.Schedules
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
    (C : ChildTrees D) (L : D.Schedules hx) {K T : Finset (Label n)}
    (hc : IsMetric c) (ht : IsKruskal (-c) K)

def rawCredit (a : C.Edge) :=
    a.1.price * ((rho:ℝ) - assignedPremium C a) + contactFee C a

theorem charge_raw (E : Finset C.Edge) :
    chargedAmount C L E = (b:ℝ)/t * ∑ a ∈ E, rawCredit C a := by
  rw [chargedAmount,mul_sum]
  apply sum_congr rfl
  intro a _
  unfold rawCredit assignedCredit contactFee
  ring

def MiddleSeparates (M : Finset (Fin (C.fullPrescription K).count)) : Prop :=
    ∀ i ∈ M, ¬ Attach (T:=K) C L i

theorem fixed_contact {E : Finset C.Edge} (hE : ∀ a ∈ E, CreditEdge C L a)
    {M : Finset (Fin (C.fullPrescription K).count)} (sep : MiddleSeparates C L (K:=K) M) :
    (((C.fullPrescription K).withMid M).links L hc ht).ledger.midLoss +
      ∑ a ∈ E, a.1.price * ((rho:ℝ) - assignedPremium C a) ≤
    ∑ i, let p := ((C.fullPrescription K).links L hc ht).ledger
         p.s i * (1-p.m i) * ((rho:ℝ)-p.π i) := by
  let p := ((C.fullPrescription K).links L hc ht).ledger
  let f (i : Fin p.count) := p.s i * (1-p.m i) * ((rho:ℝ)-p.π i)
  let j : C.Edge → Fin p.count := paidIndex C K
  let M₀ : Finset (Fin p.count) := M
  have inj : Function.Injective j := paid_injective C K
  have dis : Disjoint M₀ (E.image j) := by
    apply disjoint_left.mpr
    intro i hi he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    refine sep _ hi ⟨Fintype.equivFin C.Edge a,rfl,?_⟩
    rw [Equiv.symm_apply_apply]
    exact (hE _ ha).1
  have pay : ∑ i ∈ E.image j, f i =
      ∑ a ∈ E, a.1.price * ((rho:ℝ) - assignedPremium C a) := by
    rw [sum_image inj.injOn]
    refine sum_congr rfl fun a ha => ?_
    have signed : p.π (j a) = assignedPremium C a := assigned_premium C L hc ht a
    have cost : p.s (j a) = a.1.price := assigned_price C L hc ht a
    have zero : p.m (j a) = 0 := assigned_empty C L hc ht (hE a ha)
    change p.s (j a)*(1-p.m (j a))*((rho:ℝ)-p.π (j a)) = _
    rw [cost,signed,zero,sub_zero,mul_one]
  rw [← pay]
  change (∑ i ∈ M₀, f i) + (∑ i ∈ E.image j, f i) ≤ ∑ i, f i
  rw [← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
    mul_nonneg (mul_nonneg (p.pos i) (sub_nonneg.mpr (p.each i))) (sub_nonneg.mpr (p.cap i))

theorem fixed_all (W : Realized L T) {E : Finset C.Edge} (hE : ∀ a ∈ E, CreditEdge C L a)
    {M : Finset (Fin (C.fullPrescription K).count)} (sep : MiddleSeparates C L (K:=K) M) :
    let p := (((C.fullPrescription K).withMid M).links L hc ht).ledger
    p.midLoss + (∑ a ∈ E, rawCredit C a) + atSites L W.fixedLabel ≤ p.fix := by
  have first := fixed_contact C L hc ht hE sep
  have second := labels_paid C L hc ht W hE
  intro p
  rw [show (∑ a ∈ E, rawCredit C a) = _ from
    (sum_add_distrib (s:=E) (f:=fun a => a.1.price * ((rho:ℝ) - assignedPremium C a)) (g:=contactFee C))]
  rw [← add_assoc,add_assoc (_ + _) (∑ a ∈ E, contactFee C a)]
  exact add_le_add first second
end Reservations.Assembly
#print axioms Reservations.Assembly.fixed_all
