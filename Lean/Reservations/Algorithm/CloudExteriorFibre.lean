import CloudExteriorExposure
import CloudExteriorPrefix

/-! The restriction used by the weighted counts is precisely the
conditional fibre of the deterministic decision stack. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exposure
set_option maxHeartbeats 850000
variable {n : ℕ}

theorem matches_take (o : Outcome n) (v : List Query) (s : List Bool) (len : s.length ≤ v.length) :
    (∀ q ∈ v.zip s, answer o q.1 = q.2) ↔ s = (v.map (answer o)).take s.length := by
  induction s generalizing v with
  | nil => simp
  | cons b s ih =>
    cases v with
    | nil => simp at len
    | cons h v =>
      have bound : s.length ≤ v.length := Nat.le_of_succ_le_succ len
      simp only [List.zip_cons_cons,List.forall_mem_cons,ih v bound,List.map_cons,
        List.length_cons,List.take_succ_cons,List.cons.injEq]
      rw [eq_comm (a := b)]

theorem prefix_iff (hn : 2 ≤ n) (o : Outcome n) {s : List Bool} (len : s.length ≤ (queries n).length) :
    (prefixEvent n (code o.2.1.val) (code o.2.2.val) s).Holds o.1 ↔ o ∈ fibre decision s := by
  rw [prefixEvent,(impose_iff hn o _).2,matches_take o _ _ (by simpa using len),List.length_reverse]
  change (s.reverse = (responses o).take s.length) ↔ _
  refine ⟨?_,initial_bits len⟩
  intro eq
  induction s with
  | nil => exact mem_univ _
  | cons b s ih =>
    have front : s.length < (responses o).length := by rw [responses_length]; exact len
    rw [List.reverse_cons,List.length_cons,List.take_succ_eq_append_getElem front] at eq
    obtain ⟨old,bit⟩ := List.append_inj' eq rfl
    apply mem_filter.mpr
    refine ⟨ih (Nat.le_of_succ_le len) old,?_⟩
    rw [decision,List.getD_eq_getElem _ _ front]
    exact (List.cons.inj bit).1.symm

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.prefix_iff
