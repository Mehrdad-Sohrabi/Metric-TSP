import CloudCoverCanonicalEvidence
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Every active coordinate is readable from its chord, even for sparse indices. -/
noncomputable section
namespace Reservations.Cover.CycleTree.Order
open Finset Selection Paper.Fair
open scoped Classical
set_option maxHeartbeats 1250000

variable {I J V : Type} [Fintype J] {B : Basis V I J} {s : Option I → V → F}
  {idx : J → ℕ} (o : Order B s idx)

private theorem single_query {l : List ℕ} {k : ℕ} (nd : l.Nodup)
    (h : ∀ j, j ∈ l ↔ j = k) : l = [k] := by
  cases l with
  | nil => exact (List.not_mem_nil ((h k).mpr rfl)).elim
  | cons a l =>
    have ha : a = k := (h a).mp (by simp)
    subst a
    have hl : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      have eq := (h i).mp (List.mem_cons_of_mem _ hi)
      exact (List.nodup_cons.mp nd).1 (eq ▸ hi)
    rw [hl]

theorem chord_query (j : J) : query o.system (.inr j) = [idx j] := by
  unfold query queryAt
  apply single_query (List.nodup_range.filter _)
  intro i
  rw [List.mem_filter,List.mem_range,decide_eq_true_eq]
  change i < univ.sup idx + 1 ∧ testAt idx i (raw s B.chord (.inr j)) = 1 ↔ i = idx j
  constructor
  · rintro ⟨_,h⟩
    by_cases e : ∃ t, idx t = i
    · obtain ⟨t,rfl⟩ := e
      rw [at_index o.inj] at h
      have : t = j := by simpa [raw,eq_comm] using h
      rw [this]
    · simp [testAt,e] at h
  · rintro rfl
    exact ⟨Nat.lt_succ_of_le (le_sup (mem_univ _)),by rw [at_index o.inj];simp [raw]⟩

theorem active_units (k : ℕ) (_ : k < o.system.n) (h : o.system.test k ≠ 0) :
    ∃ i, query o.system i = [k] := by
  change testAt idx k ≠ 0 at h
  by_cases e : ∃ j, idx j = k
  · obtain ⟨j,rfl⟩ := e
    exact ⟨.inr j,o.chord_query j⟩
  · simp [testAt,e] at h

end Reservations.Cover.CycleTree.Order
#print axioms Reservations.Cover.CycleTree.Order.active_units
