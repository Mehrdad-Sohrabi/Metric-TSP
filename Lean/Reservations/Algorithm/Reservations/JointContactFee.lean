import Reservations.JointAssigned
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Unused LP premiums on attachments
We keep only the interval labels of each chosen edge and pay their
least premium. All labels of a chosen edge are absent from every common
portion, including portions on edges in other regions.
-/
noncomputable section
namespace Reservations.Assembly
open TSPGap Finset Classical RecursiveTSP Column Grid Laminar Bands.Schedules
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
    (C : ChildTrees D) (L : D.Schedules hx) {K : Finset (Label n)}
    (hc : IsMetric c) (ht : IsKruskal (-c) K)

variable {L} in
def unusedFee (p : Portions L K) (e : Label n) :=
  (mass x e - ∑ j, p.portions j e)*(c e - labelPrice c D.u e)

include hc in
theorem unused_nonneg (p : Portions L K) (e : Label n) : 0 ≤ unusedFee p e := by
  unfold unusedFee
  by_cases h : e ∈ edgeFinset n
  · exact mul_nonneg (sub_nonneg.mpr (p.used e)) (sub_nonneg.mpr
      ((base_bounds (shift_ok D) (meet_nn hc h)).1.trans (meet_le c h)))
  · have hz : mass x e = 0 := ite_eq_right h
    have hle := p.used e
    rw [hz] at hle
    rw [hz,le_antisymm hle (sum_nonneg (fun j _ => p.nn j e)),sub_self,zero_mul]

theorem label_clear {a : C.Edge} (ha : CreditEdge C L a) {e : Label n}
    (he : e ∈ (C.adj a.1 a.2).labels) :
    ∀ j, ((C.fullPrescription K).links L hc ht).portion j e = 0 := by
  let p := (C.fullPrescription K).links L hc ht
  have clear (j : Fin (Fintype.card C.Edge + (zeroEdges c K).card)) : e ∉ p.bundle j := by
    induction j using Fin.addCases with
    | left j =>
      have eq := bundle_paid C L hc ht (T:=K) j
      intro h
      have h' := (C.adj _ _).selected L (show e ∈ _ by exact (eq ▸ h))
      have same := (C.adj a.1 a.2).same hc he h'.2
      exact ha.1 (by unfold Adjacency.accept; rw [same]; exact h'.1)
    | right k =>
      exact fun h => (notMem_empty e) ((bundle_free C L hc ht (T:=K) k) ▸ h)
  exact fun j => le_antisymm (le_of_not_gt fun h => clear j (p.supported j h)) (p.nn _ _)

def contactSet (a : C.Edge) := lowAll (C.adj a.1 a.2)
def contactFee (a : C.Edge) : ℝ :=
  a.1.price * assignedPremium C a * min 1 (lowAllMass (C.adj a.1 a.2))

theorem contact_le {a : C.Edge} (ha : CreditEdge C L a) :
    contactFee C a ≤ ∑ e ∈ contactSet C a, unusedFee ((C.fullPrescription K).links L hc ht).ledger e := by
  let A := C.adj a.1 a.2
  have hs : 0 < a.1.price := D.positive _
  have heq : a.1.price * assignedPremium C a = c A.least - a.1.price := by
    rw [assignedPremium,mul_sub,mul_div_cancel₀ _ hs.ne',mul_one]
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_right 1 (lowAllMass A))
    (mul_nonneg hs.le (assigned_range C a).1)) ?_
  rw [heq,lowAllMass,mul_sum]
  refine sum_le_sum fun e h => ?_
  have hmem : e ∈ A.labels := (mem_filter.mp h).1
  have ho := off_label A.sep hmem
  have hz : ∀ j, ((C.fullPrescription K).links L hc ht).ledger.portions j e = 0 := label_clear C L hc ht ha hmem
  unfold unusedFee
  rw [mass,ite_eq_left ho,sum_eq_zero (fun j _ => hz j),sub_zero,A.price_eq hc hmem,mul_comm]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (A.cheapest.2 _ hmem) le_rfl) (hx.1 _)

include hc in
theorem contacts_distinct (E : Finset C.Edge) :
    (E : Set C.Edge).PairwiseDisjoint (contactSet C) := by
  intro a _ b _ ne
  apply disjoint_left.mpr
  intro e ha hb
  apply ne
  exact C.adj_inj ((C.adj a.1 a.2).same (b:=C.adj b.1 b.2) hc
    (mem_filter.mp ha).1 (mem_filter.mp hb).1)

include hc in
theorem contacts_pair {a : C.Edge} (ha : CreditEdge C L a) (i : Fin L.m) :
    Disjoint (contactSet C a) (pairLabels L i) := by
  apply disjoint_left.mpr
  intro e he hi
  exact ha.2 i ((C.adj a.1 a.2).same (b:=Adjacency.fromSite L i) hc (mem_filter.mp he).1 hi)

end Reservations.Assembly
