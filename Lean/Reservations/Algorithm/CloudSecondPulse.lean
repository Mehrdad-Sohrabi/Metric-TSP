import CloudSecondObservation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Refresh a designation, a single optional witness or a pivot.
Refresh operators commute on distinct coordinates. Crucially, refreshing a
pivot at k leaves membership at k intact, since the tests use lower bits. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

open scoped Classical
namespace Select

inductive Pulse (J : Type)
  | mask (k : ℕ)
  | coin (j : J)
  | flag (j : J) (b : Bool)
  | idle (k : ℕ)

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D}

namespace Pulse
def time (D : System I J A) : Pulse J → ℕ
  | .mask k => k+1
  | .coin j => D.ht j
  | .flag j _ => D.ht j
  | .idle k => k

def word (b : Bool) : Fin 16 := if b then 0 else 15
theorem word_iff (b : Bool) : (word b).val < 5 ↔ b = true := by cases b <;> decide

def move (D : System I J A) (b : Bool) (z : Outcome J A) : Pulse J → Outcome J A
  | .mask k => if b then {z with x := z.x + D.test k} else z
  | .coin j => if b then {z with s := Selection.flip j z.s} else z
  | .flag j e => {z with ω := Function.update z.ω (j,e) (word b)}
  | .idle _ => z

theorem commute {u v : Pulse J} (h : u ≠ v) (D : System I J A) (b c : Bool)
    (z : Outcome J A) :
    move D c (move D b z u) v = move D b (move D c z v) u := by
  cases u <;> cases v <;> cases b <;> cases c <;> simp only [move,ite_true,
    Bool.false_eq_true,ite_false]
  · rw [add_right_comm]
  · congr 1
    funext j
    unfold Selection.flip
    split_ifs <;> simp_all
  all_goals congr 1 <;> apply Function.update_comm <;> grind

variable (D : System I J A) (u : Pulse J) (b : Bool) (z : Outcome J A)

theorem twice (c : Bool) : move D c (move D b z u) u =
    move D (match u with | .flag _ _ => c | _ => b ^^ c) z u := by
  cases u <;> cases b <;> cases c <;> simp only [move,ite_true,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,Function.update_idem,add_assoc,double_zero,add_zero]
  all_goals first | rfl | (congr 1; funext j; simp [Selection.flip]; split_ifs <;> simp)

theorem before {k : ℕ} (hk : k ≤ time D u) {a : A} (ha : D.Below k a)
    (hn : k ≤ D.n) (C : Source D) :
    C.inSpan (move D b z u) a ↔ C.inSpan z a := by
  refine C.span_eq hn ha ?_ ?_ ?_
  · intro j hj
    cases u with
    | mask m =>
      have he : D.ht j ≤ m := by simp only [time] at hk; omega
      cases b <;> simp [move,D.mark_lower j m he]
    | _ => cases b <;> rfl
  · intro j hj
    cases u with
    | coin i =>
      have ne : j ≠ i := by intro ee; subst j; exact (lt_irrefl (D.ht i)) (lt_of_lt_of_le hj hk)
      cases b <;> simp [move,Selection.flip,ne]
    | _ => cases b <;> rfl
  intro j hj e
  cases u with
  | flag i d =>
    have ne : (j,e) ≠ (i,d) := by
      intro he
      have eq : j = i := congrArg Prod.fst he
      subst i
      exact (lt_irrefl _) (lt_of_lt_of_le hj hk)
    simp only [move,TrialWords.includeExtra,Function.update_of_ne ne]
  | _ => cases b <;> rfl

theorem read_move {k : ℕ} (hk : k ≤ time D u) (hn : k ≤ D.n)
    (C : Source D) {x y : Outcome J A} {t : Test J A} (ht : Valid D k t)
    (he : C.read x t = C.read y t) :
    C.read (move D b x u) t = C.read (move D b y u) t := by
  cases t with
  | span a =>
    simp only [Source.read,before D u b _ hk ht.2 hn C] at he ⊢
    exact he
  | mask a =>
    have hxy : x.x a = y.x a := by
      simp only [Source.read] at he
      rcases binary (x.x a) with h|h <;> rcases binary (y.x a) with g|g <;>
        simp [h,g] at he ⊢
    rw [Bool.eq_iff_iff]
    simp only [Source.read,decide_eq_true_eq]
    cases u <;> cases b <;> simp only [move,ite_true,Bool.false_eq_true,ite_false,
      LinearMap.add_apply,hxy]
  | bit j =>
    change x.s j = y.s j at he
    cases u <;> cases b <;> simp only [Source.read,move,ite_true,Bool.false_eq_true,ite_false,
      Selection.flip,he]
  | extra j d =>
    rw [Bool.eq_iff_iff] at he ⊢
    simp only [Source.read,decide_eq_true_eq] at he ⊢
    cases u with
    | flag i e =>
      by_cases eq : (j,d) = (i,e)
      · simp only [Source.read,move,TrialWords.includeExtra,eq,Function.update_self]
      simpa only [Source.read,move,TrialWords.includeExtra,Function.update_of_ne eq] using he
    | _ => cases b <;> exact he

end Pulse

theorem Knows.move {k m : ℕ} {f : Outcome J A → ℝ} (hf : Knows C k m f)
    {u : Pulse J} (hk : k ≤ u.time D) (hn : k ≤ D.n) (b : Bool) :
    Knows C k m (fun x => f (u.move D b x)) := by
  obtain ⟨L,hL,hv,h⟩ := hf
  exact ⟨L,hL,hv,fun x y he => h _ _ (fun t ht =>
    u.read_move D b hk hn C (hv t ht) (he t ht))⟩

end Select
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Select.Knows.move


