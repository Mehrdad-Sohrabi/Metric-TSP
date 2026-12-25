import Reservations.PathLengthLimit

/-!
# Unmarked residual blocks with no long strings
In this case a positive local charge forces one or two strings,
and at least two isolated terminals.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3800000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

theorem short_unmarked_limit {t p k z F N : ℕ} (ht : 3 ≤ t) (hp : p+2*k ≤ t) (hk : 1 ≤ k)
    (hn : N = (t-p-2*k)+k+z) (hf : F ≤ z+2*((t-p-2*k)+k))
    (hl : ¬ LowTest t 0 p k z F) (hv : ¬ RetainedTest t 0 p k z F N)
    (hr : ¬ TrialTest t 0 p k z F (z+2*((t-p-2*k)+k))) (hu : t = 3 → p = 0) :
    k = 1 ∧ 2 ≤ F ∧ F ≤ z+2 ∧ ((t = 4 ∧ p = 2 ∧ z ≤ 1) ∨ (t = 5 ∧ p = 3 ∧ z = 1)) := by
  unfold LowTest RetainedTest TrialTest contactMarks at *
  simp only [min_eq_left (Nat.zero_le _)] at hl hv hr
  have ha : t = p+2*k := by omega
  have hb : k = 1 := by omega
  have hc : 4 ≤ t := by omega
  by_cases h : z = 0 <;> refine ⟨hb,?_,?_,?_⟩ <;> omega

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree)
include A

theorem excess_dimensions (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    let t := (q.terminals J).card
    let p := (q.isolates J).card
    let k := (q.heavyClasses (B.heavy J) J).card
    let N := (J ∩ q.ordinary).card
    let e := N-(q.strings J).card
    N = (t-p-2*k)+k+q.cycles J+e ∧ P.dense J ≤ q.cycles J + 2*((t-p-2*k)+k)+e := by
  have hb := (mem_filter.mp hj.1).1
  have h := B.basis J hb
  have ht := q.portion_forest A.tree hb
  have hk := B.fixed_on A.extendsFixed hb
  have h₁ := q.completion_count hj.1 h ht hk
  have h₂ := q.rank_excess hj h ht hk
  have h₃ := q.classes_bound hj.1 h (q.relevant_two hj)
  have h₄ := P.inner_le_length hx hq hj
  have h₅ := P.dense_eq hx hq hj A
  dsimp only
  constructor <;> omega

theorem focused_lengths (hx : x ∈ subtourLP n) (hq : q.Full) (h : P.Focused J)
    (hv : ¬ P.retainedProfile J) :
    let e := (J ∩ q.ordinary).card-(q.strings J).card
    (q.terminals J).card ≤ 8+3*e ∧ (q.isolates J).card ≤ 4+3*e ∧ q.cycles J ≤ 5+3*e := by
  have hj := h.rel
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have hp := q.classes_bound hj.1 (B.basis _ (mem_filter.mp hj.1).1) (q.relevant_two hj)
  obtain ⟨hn,hd⟩ := P.excess_dimensions A hx hq hj
  refine length_limit h.pending.2.1 (card_le_card (q.mark_terminal_base J)) ?_
    (by omega) hk hn ((P.fails_le_dense J).trans hd) h.noLow hv
  intro he
  refine ⟨?_,marked_rank hx hq hj (eq_of_subset_of_card_le (q.mark_terminal_base J) he.ge).ge⟩
  by_contra hodd
  have := q.odd_mark_bound (mem_filter.mp hj.1).1 (by omega)
  omega

theorem focused_short_unmarked (hx : x ∈ subtourLP n) (hq : q.Full) (h : P.Focused J)
    (hv : ¬ P.retainedProfile J) (hm : (q.marked J).card = 0)
    (hs : (J ∩ q.ordinary).card = (q.strings J).card) :
    (q.heavyClasses (B.heavy J) J).card = 1 ∧ 2 ≤ P.failures J ∧ P.failures J ≤ q.cycles J+2 ∧
      (((q.terminals J).card = 4 ∧ (q.isolates J).card = 2 ∧ q.cycles J ≤ 1) ∨
      ((q.terminals J).card = 5 ∧ (q.isolates J).card = 3 ∧ q.cycles J = 1)) := by
  have hj := h.rel
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have hp := q.classes_bound hj.1 (B.basis _ (mem_filter.mp hj.1).1) (q.relevant_two hj)
  obtain ⟨hn,hd⟩ := P.excess_dimensions A hx hq hj
  rw [hs,Nat.sub_self,add_zero] at hn hd
  have hl := h.noLow
  have hu := P.inner_le_length hx hq hj
  have he := P.dense_eq hx hq hj A
  rw [show P.innerFailures J = 0 by omega,add_zero] at he
  have hr : ¬ P.trialProfile J := fun h' => h.pending.2.2 (.inr (.inr h'))
  rw [trialProfile,hm,he] at hr
  rw [lowProfile,hm] at hl
  rw [retainedProfile,hm,hs] at hv
  exact short_unmarked_limit h.pending.2.1 (by omega) hk hn ((P.fails_le_dense J).trans hd)
    hl hv hr (fun ht => (h.three ht).1)

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.focused_short_unmarked
#print axioms Reservations.Bands.Region.Schedule.PriceRun.focused_lengths
