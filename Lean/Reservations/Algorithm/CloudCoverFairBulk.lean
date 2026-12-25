import CloudCoverFairProfiles
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Uniform supports for finite families of tests. The supports are
chosen before the responding mask and designation vector. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 1350000
set_option maxRecDepth 8400

variable {I J A α β R : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {k m : ℕ} {f : R → Mask A → (J → Bool) → α}

theorem Depends.family_sets (U : Finset R) (h : ∀ r ∈ U, Depends D k (f r)) :
    ∃ P : Finset I, ∃ Q : Finset J, P.card + Q.card ≤ U.card*k ∧
    ∀ (x : Mask A) (s : J → Bool) (y : Mask A) (t : J → Bool), (∀ i ∈ P, x (D.raw i) = y (D.raw i)) →
      (∀ j ∈ Q, s j = t j) → ∀ r ∈ U, f r x s = f r y t := by
  induction U using Finset.induction with
  | empty => exact ⟨∅,∅,by simp,fun _ _ _ _ _ _ _ hr => (notMem_empty _ hr).elim⟩
  | @insert a U ha ih =>
    obtain ⟨P,Q,sz,v⟩ := ih (fun r hr => h r (mem_insert_of_mem hr))
    obtain ⟨P',Q',sz',v'⟩ := h a (mem_insert_self _ _)
    refine ⟨P ∪ P',Q ∪ Q',?_,?_⟩
    · rw [card_insert_of_notMem ha,Nat.add_mul,Nat.one_mul]
      have := card_union_le P P'
      have := card_union_le Q Q'
      omega
    intro x s y t hp hq r hr
    rcases mem_insert.mp hr with he | hu
    · subst r
      exact v' x s y t (fun i hi => hp i (mem_union_right _ hi))
        (fun j hj => hq j (mem_union_right _ hj))
    exact v x s y t (fun i hi => hp i (mem_union_left _ hi))
      (fun j hj => hq j (mem_union_left _ hj)) r hu

theorem Depends.family (U : Finset R) (size : U.card ≤ m)
    (h : ∀ r ∈ U, Depends D k (f r)) :
    Depends D (m*k) (fun x s => fun r : U => f r.val x s) := by
  obtain ⟨P,Q,sz,v⟩ := Depends.family_sets U h
  exact ⟨P,Q,sz.trans (Nat.mul_le_mul_right k size),
    fun x s y t hp hq => funext fun r => v x s y t hp hq r.val r.property⟩

theorem Depends.bulk (U : Finset R) (size : U.card ≤ m)
    (h : ∀ r ∈ U, Depends D k (f r))
    {g : Mask A → (J → Bool) → β}
    (e : ∀ x s y t, (∀ r ∈ U, f r x s = f r y t) → g x s = g y t) :
    Depends D (m*k) g := by
  obtain ⟨P,Q,sz,v⟩ := Depends.family_sets U h
  exact ⟨P,Q,sz.trans (Nat.mul_le_mul_right k size),
    fun x s y t hp hq => e x s y t (v x s y t hp hq)⟩

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.Depends.bulk
