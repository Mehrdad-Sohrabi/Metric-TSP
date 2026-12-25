import Reservations.TreeExtra

/-!
# Disjoint simultaneous edits

All edge multisets retain physical multiplicity. The disjointness condition
is across selected indices only. Repeated copies at one index are permitted.
-/

noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing

variable {ι : Type} {n : ℕ}

theorem count_many (e : Label n) (D : Finset ι) (A : ι → Edges n) :
    Multiset.count e (∑ i ∈ D, A i) = ∑ i ∈ D, Multiset.count e (A i) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    rw [sum_insert hi, sum_insert hi, Multiset.count_add, ih]

theorem mem_some {e : Label n} (D : Finset ι) (A : ι → Edges n) :
    e ∈ (∑ i ∈ D, A i) ↔ ∃ i ∈ D, e ∈ A i := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    rw [sum_insert hi, Multiset.mem_add, ih]
    simp

theorem cost_sum (c : Vec n) (D : Finset ι) (A : ι → Edges n) :
    cost c (∑ i ∈ D, A i) = ∑ i ∈ D, cost c (A i) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp [cost]
  | @insert i D hi ih =>
    rw [sum_insert hi, sum_insert hi, cost_add, ih]

theorem count_at_owner (D : Finset ι) (L : ι → Edges n)
    {i : ι} (hi : i ∈ D) {e : Label n}
    (hoff : ∀ j ∈ D, j ≠ i → e ∉ L j) :
    Multiset.count e (∑ j ∈ D, L j) = Multiset.count e (L i) := by
  rw [count_many]
  exact sum_eq_single_of_mem i hi (fun j hj hne =>
    Multiset.count_eq_zero_of_notMem (hoff j hj hne))

theorem sub_many {G : Edges n} (D : Finset ι) (L : ι → Edges n)
    (hsub : ∀ i ∈ D, L i ≤ G)
    (sep : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → ∀ e ∈ L i, e ∉ L j) :
    (∑ i ∈ D, L i) ≤ G := by
  classical
  apply Multiset.le_iff_count.mpr
  intro e
  by_cases he : e ∈ (∑ i ∈ D, L i)
  · obtain ⟨i, hi, he⟩ := (mem_some D L).mp he
    rw [count_at_owner D L hi (e := e) (fun j hj hne => sep i hi j hj hne.symm e he)]
    exact Multiset.count_le_of_le _ (hsub i hi)
  rw [Multiset.count_eq_zero_of_notMem he]
  exact Nat.zero_le _

theorem preserve {G : Edges n} (D : Finset ι) (L : ι → Edges n)
    (hsub : (∑ i ∈ D, L i) ≤ G) {i : ι} (hi : i ∈ D) {e : Label n}
    (he : e ∈ G - L i) (hoff : ∀ j ∈ D, j ≠ i → e ∉ L j) :
    e ∈ G - (∑ j ∈ D, L j) := by
  have hbound := Multiset.count_le_of_le e hsub
  rw [← Multiset.count_pos, Multiset.count_sub] at he ⊢
  have hcount := count_at_owner D L hi hoff
  omega

end Reservations.Exterior.Exchange
#print axioms Reservations.Exterior.Exchange.sub_many
#print axioms Reservations.Exterior.Exchange.cost_sum
#print axioms Reservations.Exterior.Exchange.mem_some
#print axioms Reservations.Exterior.Exchange.preserve
