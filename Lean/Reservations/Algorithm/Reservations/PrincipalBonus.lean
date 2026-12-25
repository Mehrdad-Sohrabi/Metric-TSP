import Reservations.PairMargins
import Reservations.PairCapacity

/-!
# Primary-site margins, Sections 10 and 12

The low-mass slack at a primary step pays for any high set of
principal contacts up to one unit of mass, whenever the mate is
still high. This includes the contact with largest premium used for
the fixed-credit upgrade and the anchor comparison.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1400000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T : Labels n} {i : Fin P.m} {A : Piece n} {e : Label n}
    {D : Labels n} {t : ℝ}

def Principal (P : Schedules d hx) (i : Fin P.m) := (P.step i).increase (P.site i) = 0

theorem principal_bills (hp : P.Principal i) (ha : A ∈ (P.step i).ends) :
    P.bills t i A ⊆ betweenEdges A (P.C i) := by
  intro e he
  obtain ⟨D,k,hD⟩ := P.locate ha he
  obtain ⟨B,hb,h⟩ := k.touch (P.bill_stage he) ha hD
  have eq := k.equal (P.primary i) hb ((P.avail i).single hp (k.sub hb) ha h.symm)
  subst D
  exact hD

theorem principal_crossing (hp : P.Principal i) (ha : A ∈ (P.step i).ends)
    (hb : D ⊆ betweenEdges A (P.C i)) (hc : ∀ e ∈ D, t ≤ c e) :
    P.sent t i A+(∑ e ∈ D, x e) ≤ P.cap i A := by
  have pp : P.bills t i A ⊆ betweenEdges A (P.C i) := principal_bills hp ha
  have hd : Disjoint (P.bills t i A) D :=
    disjoint_left.mpr (fun e he h => (P.bill_cost he).not_ge (hc e h))
  unfold sent
  rw [← sum_union hd]
  refine (mass_sub hx (union_subset pp hb)).trans ?_
  rw [Region.Step.ends,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact (P.cap_principal i).1
  · exact (P.cap_principal i).2

namespace Realized
variable (Q : Realized P T)

def corrected (t : ℝ) (i : Fin P.m) : ℝ :=
  ((P.bought T t i).card:ℝ) +
    (if c (Q.plan.alt i) < t ∧ t ≤ min (c (Q.plan.a i)) (c (Q.plan.b i)) then 1 else 0)

theorem corrected_nn (t : ℝ) (i : Fin P.m) : 0 ≤ Q.corrected t i :=
  add_nonneg (Nat.cast_nonneg _) (ite_nonneg zero_le_one le_rfl)

theorem corrected_eq (t : ℝ) (i : Fin P.m) :
    Q.ψ t i = Q.corrected t i + P.cap i (P.U i) + P.cap i (P.V i) - 1 -
      (if c (Q.plan.a i) < t then (P.trial i).z else 0) - (∑ e ∈ P.billing t i, x e) := by
  unfold ψ corrected charge cap excess
  ring

theorem corrected_ge (hT : Greedy P.priorityKey T)
    (h : t ≤ c (Q.plan.a i))
    (h' : c (Q.plan.alt i) < t ∨ c (Q.plan.b i) < t) :
    1 ≤ Q.corrected t i := by
  unfold corrected
  by_cases hb : c (Q.plan.b i) < t
  · have hh : 1 ≤ (P.bought T t i).card := by
      have hcount := Q.counted hT t i
      rw [ite_eq_left hb] at hcount
      omega
    exact (show (1:ℝ) ≤ (P.bought T t i).card by exact_mod_cast hh).trans
      (le_add_of_nonneg_right (ite_nonneg zero_le_one le_rfl))
  · rw [ite_eq_left (And.intro (h'.resolve_right hb) (le_min h (le_of_not_gt hb)))]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem primary_margin (hT : Greedy P.priorityKey T) (hp : P.Principal i)
    (h : t ≤ c (Q.plan.a i)) {U V : Labels n}
    (hu : U ⊆ betweenEdges (P.U i) (P.C i)) (hv : V ⊆ betweenEdges (P.V i) (P.C i))
    (cu : ∀ e ∈ U, t ≤ c e) (cv : ∀ e ∈ V, t ≤ c e) :
    min 1 ((∑ e ∈ U, x e)+(∑ e ∈ V, x e)) ≤ Q.ψ t i := by
  have lu : P.U i ∈ (P.step i).ends := mem_insert_self _ _
  have lv : P.V i ∈ (P.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have ht := Q.total_low i t
  rw [Q.corrected_eq,ite_eq_right h.not_gt]
  rw [ite_eq_right h.not_gt] at ht
  by_cases a : c (Q.plan.alt i) < t ∨ c (Q.plan.b i) < t
  · refine (min_le_right _ _).trans ?_
    linarith only [ht,Q.corrected_ge hT h a,principal_crossing hp lu hu cu,
      principal_crossing hp lv hv cv]
  · have au := not_or.mp a
    have z₁ : P.sent t i (P.U i) = 0 := P.sent_none fun f hf =>
      au.1 (((Q.repair i).2.2 f (principal_bills hp lu hf)).trans_lt (P.bill_cost hf))
    have z₂ : P.sent t i (P.V i) = 0 := P.sent_none fun f hf =>
      au.2 (((Q.second i).2.2 f (principal_bills hp lv hf)).trans_lt (P.bill_cost hf))
    refine (min_le_left _ _).trans ?_
    linarith only [ht,z₁,z₂,Q.corrected_nn t i,P.cap_min lu,P.cap_min lv]

end Realized
end Reservations.Bands.Schedules
