import Reservations.JointSiteFlow
import Reservations.PathMiddleExtension
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Fixed credits on the actual covering-tree edges, §§7 and 12
An edge used as an attachment has no common portion. Its cheapest
premium is paid back in proportion to its interval mass, independently
of the role that edge plays in the directional pools.
-/
noncomputable section
namespace Reservations.Assembly
open TSPGap Finset Classical RecursiveTSP Column Grid Laminar
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
    (C : ChildTrees D) (L : D.Schedules hx) {K : Finset (Label n)}

def paidIndex (K : Finset (Label n)) (a : C.Edge) :
    Fin (Fintype.card C.Edge + (zeroEdges c K).card) :=
  Fin.castAdd _ (Fintype.equivFin C.Edge a)

theorem paid_injective (K : Finset (Label n)) :
    Function.Injective (paidIndex C K) := by
  intro i j eq
  exact (Fintype.equivFin C.Edge).injective (Fin.castAdd_injective _ _ eq)

def assignedPremium (a : C.Edge) : ℝ :=
  c (C.adj a.1 a.2).least / a.1.price - 1

def assignedCredit (_L : D.Schedules hx) (a : C.Edge) : ℝ :=
  ((b:ℝ)/t) * ((rho:ℝ) - (1-min 1 (lowAllMass (C.adj a.1 a.2))) * assignedPremium C a)

def CreditEdge (a : C.Edge) : Prop :=
  ¬ (C.adj a.1 a.2).accept L ∧ ∀ i : Fin L.m, (C.adj a.1 a.2).endpoints ≠ (L.step i).ends

def chargedAmount (E : Finset C.Edge) :=
   ∑ a ∈ E, a.1.price * assignedCredit C L a

theorem assigned_range (a : C.Edge) :
    0 ≤ assignedPremium C a ∧ assignedPremium C a ≤ (rho:ℝ) := by
  have hs : 0 < a.1.price := D.positive _
  have h : a.1.price ≤ c (C.adj a.1 a.2).least ∧
      c (C.adj a.1 a.2).least < (mu:ℝ)*a.1.price := (C.adj a.1 a.2).range
  unfold assignedPremium
  constructor
  · exact sub_nonneg.mpr ((one_le_div hs).mpr h.1)
  · rw [sub_le_iff_le_add,div_le_iff₀ hs]
    convert h.2.le using 2
    norm_num [mu,rho]

theorem assigned_floor (a : C.Edge) :
    (b:ℝ)/t * rho * min 1 (lowAllMass (C.adj a.1 a.2)) ≤ assignedCredit C L a := by
  rw [assignedCredit,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ path_b_nonneg
  linarith only [mul_le_mul_of_nonneg_left (assigned_range C a).2
    (sub_nonneg.mpr (min_le_left 1 (lowAllMass (C.adj a.1 a.2))))]

variable (hc : IsMetric c) (ht : IsKruskal (-c) K)

theorem assigned_price (a : C.Edge) :
    ((C.fullPrescription K).links L hc ht).s (paidIndex C K a) = a.1.price := by
  have h := full_s_paid C L hc ht (T:=K) (Fintype.equivFin C.Edge a)
  exact h.trans (congrArg (fun w : C.Edge => w.1.price) ((Fintype.equivFin C.Edge).symm_apply_apply a))

theorem assigned_premium (a : C.Edge) :
    ((C.fullPrescription K).links L hc ht).π (paidIndex C K a) = assignedPremium C a := by
  have val : ((C.fullPrescription K).links L hc ht).least (paidIndex C K a) = (C.adj a.1 a.2).least := by
    have h := full_least_paid C L hc ht (T:=K) (Fintype.equivFin C.Edge a)
    exact h.trans (congrArg (fun w : C.Edge => (C.adj w.1 w.2).least) ((Fintype.equivFin C.Edge).symm_apply_apply a))
  have h := ((C.fullPrescription K).links L hc ht).price (paidIndex C K a)
  rw [val,assigned_price] at h
  have hs : 0 < a.1.price := D.positive _
  rw [assignedPremium,eq_sub_iff_add_eq,eq_div_iff hs.ne']
  linarith only [h]

theorem assigned_empty {a : C.Edge} (hi : CreditEdge C L a) :
    ((C.fullPrescription K).links L hc ht).ledger.m (paidIndex C K a) = 0 := by
  apply ledger_attach C L hc ht
  refine ⟨Fintype.equivFin C.Edge a,rfl,?_⟩
  rw [Equiv.symm_apply_apply]
  exact hi.1

end Reservations.Assembly
