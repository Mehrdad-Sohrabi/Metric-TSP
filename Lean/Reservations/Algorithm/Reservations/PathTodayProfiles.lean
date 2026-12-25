import Reservations.PathTodayNumeric
import Reservations.PathTodayPressure
import Reservations.PathResidualLeaves

/-!
# §6.7. Reduction after the string exchanges

The incidence calculation replaces D by D-z in the high-rate test.
In particular a connected heavy basis without any isolated terminals
is paid whenever it has no marks, independently of the cycle rank.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def shiftedProfile (J : Finset (Piece n)) :=
  ShiftedTest (q.terminals J).card (q.marked J).card (q.isolates J).card
    (q.heavyClasses (B.heavy J) J).card (q.cycles J) (P.failures J) (P.dense J)

theorem shifted_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (h : P.shiftedProfile J) :
    P.blockNet A G J ≤ q.pressureCredit J := by
  have hh := B.basis _ (mem_filter.mp hj.1).1
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have hp := q.classes_bound hj.1 hh (q.relevant_two hj)
  have he := shifted_numeric (t:=(q.terminals J).card) (m:=(q.marked J).card)
    (p:=(q.isolates J).card) (z:=q.cycles J) (F:=P.failures J) (D:=P.dense J)
    hk (by omega) h
  have hf := P.shifted_funding A G hx hq hs hsat hj
  unfold residualMarks endPenalty spare at hf
  push_cast at hf
  linarith only [he,hf,q.direct_nonneg hx hq hj.1,Nat.cast_nonneg (α:=ℝ) (P.innerFailures J)]

def middleProfile (J : Finset (Piece n)) :=
  MiddleTest (q.terminals J).card (q.marked J).card (q.isolates J).card
    (q.heavyClasses (B.heavy J) J).card (q.cycles J) (P.failures J) (P.dense J)

theorem middle_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (h : P.middleProfile J) :
    P.blockNet A G J ≤ q.pressureCredit J := by
  have hh := B.basis _ (mem_filter.mp hj.1).1
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have hp := q.classes_bound hj.1 hh (q.relevant_two hj)
  have he := middle_numeric (t:=(q.terminals J).card) (m:=(q.marked J).card)
    (p:=(q.isolates J).card) (z:=q.cycles J) (F:=P.failures J) (D:=P.dense J)
    hk (by omega) h
  have hf := P.middle_funding A G hx hq hs hsat hj
  unfold residualMarks endPenalty spare at hf
  push_cast at hf
  linarith only [he,hf,q.direct_nonneg hx hq hj.1,Nat.cast_nonneg (α:=ℝ) (P.innerFailures J)]

include A in
theorem reduced_connected (hx : x ∈ subtourLP n) (hq : q.Full)
    (h : P.ResidualCase J) (hd : ¬P.shiftedProfile J) (hp : (q.isolates J).card = 0)
    (hk : (q.heavyClasses (B.heavy J) J).card = 1) :
    ConnectedRemainder (q.terminals J).card (q.marked J).card (q.cycles J) (P.failures J) := by
  have hj := h.focused.rel
  have hb := (mem_filter.mp hj.1).1
  have hc := q.completion_count hj.1 (B.basis J hb) (q.portion_forest A.tree hb)
    (B.fixed_on A.extendsFixed hb)
  have hr := q.rank_excess hj (B.basis J hb) (q.portion_forest A.tree hb)
    (B.fixed_on A.extendsFixed hb)
  have h₀ := P.inner_le_completions hj A
  have he := P.dense_eq hx hq hj A
  have ht := h.focused.pending.2.1
  have hm := card_le_card (q.mark_terminal_base J)
  have hd' : P.dense J = q.cycles J + 2*((q.terminals J).card-1) := by omega
  have htr : ¬ P.trialProfile J := fun h' => h.focused.pending.2.2 (.inr (.inr h'))
  rw [trialProfile,hp,hk,hd'] at htr
  have hl := h.focused.noLow
  rw [lowProfile,hp,hk] at hl
  rw [shiftedProfile,hp,hk,hd'] at hd
  refine shifted_connected ht hm ?_ ?_ ?_ ((P.fails_le_dense J).trans_eq hd')
    (P.failure_limit A hx hq hj) hl hd
  · intro hall
    refine ⟨marked_rank hx hq hj (eq_of_subset_of_card_le (q.mark_terminal_base J) hall.ge).ge,?_⟩
    by_contra hodd
    have := q.odd_mark_bound hb (by omega)
    omega
  · intro hem
    have := q.marked_string_bound hj hem
    omega
  unfold TrialTest contactMarks at htr
  omega

/-- The structural restrictions forced by a strictly positive local gap.
They count terminals, marks, isolates, cycle rank and actual misses within
a single block and impose no size restriction on the metric instance. -/
structure PriceRemainder (J : Finset (Piece n)) : Prop where
  shape : P.ResidualCase J
  outside : ¬ P.shiftedProfile J
  noMiddle : ¬ P.middleProfile J
  midLimits : let t := (q.terminals J).card
              let m := (q.marked J).card
              let b := P.innerFailures J
              t ≤ 8+2*b ∧ (m < t → t ≤ 6+2*b) ∧ (m+2 ≤ t → t ≤ 5+2*b) ∧
                (m = 0 → t ≤ 5+2*b)
  connected : (q.isolates J).card = 0 → (q.heavyClasses (B.heavy J) J).card = 1 →
    ConnectedRemainder (q.terminals J).card (q.marked J).card (q.cycles J) (P.failures J)
  last : (q.isolates J).card = 0 → (q.heavyClasses (B.heavy J) J).card = 1 →
    let t := (q.terminals J).card
    let m := (q.marked J).card
    let z := q.cycles J
    let F := P.failures J
    (t = 6 → m = 6) ∧ (t = 5 → z = 4 → 12 ≤ F) ∧
      (t = 4 → m = 4 → z = 3 → 6 ≤ F)
  limits : let t := (q.terminals J).card
           let p := (q.isolates J).card
           let m := (q.marked J).card
           let b := P.innerFailures J
           let z := q.cycles J
           p ≤ 5+2*b ∧ t ≤ 10+3*b ∧ z ≤ 7+2*b ∧
           (m < t → t ≤ 8+3*b ∧ z ≤ 5+2*b) ∧
           (m = 0 → t ≤ 5+2*b ∧ p ≤ 3+2*b ∧ z ≤ 3+2*b)

theorem priceRemainder_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : P.PriceRemainder J := by
  have hres := P.residualCase_of_pos A G hx hq hs hf hsat hp hj h
  have hr := hres.focused.rel
  have hd : ¬ P.shiftedProfile J := by
    intro h'
    have hn := P.xp_nn A G hx hq hf (mem_filter.mp hj).1
    have hb := q.bridgeCreditAt_nn hx hj
    rw [localGap,ite_eq_left hr.2] at h
    linarith only [h,hb,hn,P.shifted_paid A G hx hq hs hsat hr h']
  have he : ¬ P.middleProfile J := by
    intro h'
    have hn := P.xp_nn A G hx hq hf (mem_filter.mp hj).1
    have hb := q.bridgeCreditAt_nn hx hj
    rw [localGap,ite_eq_left hr.2] at h
    linarith only [h,hb,hn,P.middle_paid A G hx hq hs hsat hr h']
  have hr' := P.reduced_connected A hx hq hres hd
  have hk := q.classes_positive hr.2.1 (B.heavy J)
  have hc := q.classes_bound hj (B.basis _ (mem_filter.mp hj).1) (q.relevant_two hr)
  have parity : (q.marked J).card = (q.terminals J).card → (q.terminals J).card % 2 = 0 := by
    intro hm
    by_contra hn
    have := q.odd_mark_bound (mem_filter.mp hj).1 (by omega)
    omega
  have hmid := middle_limits hk (by omega) (card_le_card (q.mark_terminal_base J)) parity
    (P.fails_le_dense J) (P.dense_eq hx hq hr A) hres.focused.noLow hd he
  refine ⟨hres,hd,he,hmid,hr',?_,?_⟩
  · intro hp' hk'
    refine middle_connected (hr' hp' hk') ?_
    have hb := (mem_filter.mp hj).1
    have hc' := q.completion_count hj (B.basis J hb) (q.portion_forest A.tree hb)
      (B.fixed_on A.extendsFixed hb)
    have hi' := P.inner_le_completions hr A
    have hf' := P.dense_eq hx hq hr A
    have hd' : P.dense J = q.cycles J + 2*((q.terminals J).card-1) := by omega
    rwa [middleProfile,hp',hk',hd'] at he
  exact shifted_limits hk (by omega) (card_le_card (q.mark_terminal_base J))
    (P.fails_le_dense J) (P.dense_eq hx hq hr A) hres.focused.noLow hd

theorem connected_unmarked_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (hi : (q.isolates J).card = 0)
    (hk : (q.heavyClasses (B.heavy J) J).card = 1) (hm : (q.marked J).card = 0) :
    P.localGap A G J ≤ 0 := by
  by_contra! h
  have hc := (P.priceRemainder_of_pos A G hx hq hs hf hsat hp hj h).connected hi hk
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hc.bounds
  omega

theorem connected_shifted_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (hi : (q.isolates J).card = 0)
    (hk : (q.heavyClasses (B.heavy J) J).card = 1)
    (hh : 7 ≤ (q.terminals J).card ∨ 6 ≤ q.cycles J ∨
      (q.marked J).card + 3 ≤ (q.terminals J).card ∨
      5 ≤ (q.terminals J).card ∧ (q.marked J).card + 2 ≤ (q.terminals J).card ∨
      (q.terminals J).card = 6 ∧ (q.marked J).card < 6) :
    P.localGap A G J ≤ 0 := by
  by_contra! h
  have r := P.priceRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hc := r.connected hi hk
  have hl := (r.last hi hk).1
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hc.bounds
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.priceRemainder_of_pos
#print axioms Reservations.Bands.Region.Schedule.PriceRun.connected_unmarked_paid
#print axioms Reservations.Bands.Region.Schedule.PriceRun.connected_shifted_paid
