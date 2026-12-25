import Reservations.PathTodayPolesPay
import Reservations.PathTodayNoMarks
import Reservations.PathTodaySolePay

/-!
# §6.7. Support after the two-pole and skipped-string payments

An unpaid unmarked block with no internal misses would have exactly one
string, both end tests missing and two isolates. All other unmarked
blocks with no internal misses satisfy the full local price comparison.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

structure OpenPrice (J : Finset (Piece n)) : Prop where
  support : P.PriceRemainder J
  poles : q.TwoPoles J → q.cycles J = 0
  unmarked : (q.marked J).card = 0 → P.innerFailures J = 0 →
    (q.terminals J).card = 4 ∧ (q.isolates J).card = 2 ∧
      q.cycles J = 0 ∧ (q.strings J).card = 1 ∧ P.failures J = 2
  long : (q.marked J).card = 0 → (q.strings J).card < (J ∩ q.ordinary).card
  bridge : (q.marked J).card = 0 → 1 ≤ q.cycles J → 1 ≤ (q.innerBridges J).card

theorem openPrice_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : P.OpenPrice J := by
  have r := P.priceRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.shape.focused.rel
  have poles (g : q.TwoPoles J) : q.cycles J = 0 := by
    by_contra hz
    have hm : 2 ≤ (q.strings J).card := by rw [g.rank];omega
    have hn := P.xp_nn A G hx hq hf (mem_filter.mp hj).1
    have hb := q.bridgeCreditAt_nn hx hj
    rw [localGap,ite_eq_left hr.2] at h
    linarith only [h,hb,hn,P.poles_paid A G hx hq hs hsat g hm]
  have free (hm : (q.marked J).card = 0) (hi : P.innerFailures J = 0) :
      (q.terminals J).card = 4 ∧ (q.isolates J).card = 2 ∧
        q.cycles J = 0 ∧ (q.strings J).card = 1 ∧ P.failures J = 2 := by
    have hk := q.classes_positive hr.2.1 (B.heavy J)
    have hc := q.classes_bound hj (B.basis _ (mem_filter.mp hj).1) (q.relevant_two hr)
    have ht : 4 ≤ (q.terminals J).card := by
      have ht := r.shape.focused.pending.2.1
      by_contra! hn
      obtain ⟨h₁,h₂,_⟩ := r.shape.focused.three (by omega)
      have := (r.connected h₁ h₂).bounds.1
      omega
    have he := P.dense_eq hx hq hr A
    rw [hi,add_zero] at he
    have hl := r.shape.focused.noLow
    have hb := r.outside
    rw [lowProfile,hm] at hl
    rw [shiftedProfile,hm] at hb
    obtain ⟨h₁,h₂,h₃⟩ := no_marks_limits hk (by omega) ht (P.fails_le_dense J) he hl hb
    have g : q.TwoPoles J := ⟨hr,h₂,by omega⟩
    have hz := poles g
    have hs₀ := g.rank
    omega
  refine ⟨r,poles,free,?_,?_⟩
  · intro hm
    by_contra! hlen
    have hl := P.inner_le_length hx hq hr
    obtain ⟨ht,hi,hz,h₁,hf'⟩ := free hm (by omega)
    have h₂ : (J ∩ q.ordinary).card = 1 := by omega
    have he := P.sole_net A G hx hq hs hsat hr ht hi hm hz h₁ h₂ hf'
    have hn := P.xp_nn A G hx hq hf (mem_filter.mp hj).1
    have hb := q.bridgeCreditAt_nn hx hj
    rw [localGap,ite_eq_left hr.2] at h
    linarith only [h,he,hn,hb,q.pressureCredit_nn J]
  intro hm hz
  have he := P.inner_le_bridges A hj
  by_contra! hn
  have := (free hm (by omega)).2.2.1
  omega

theorem unmarked_short_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (hm : (q.marked J).card = 0)
    (h : (J ∩ q.ordinary).card ≤ (q.strings J).card) : P.localGap A G J ≤ 0 := by
  exact le_of_not_gt fun hg =>
    h.not_gt ((P.openPrice_of_pos A G hx hq hs hf hsat hp hj hg).long hm)

theorem unmarked_no_bridges (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (hm : (q.marked J).card = 0) (hz : 1 ≤ q.cycles J)
    (hb : q.innerBridges J = ∅) : P.localGap A G J ≤ 0 := by
  by_contra! h
  have ht := (P.openPrice_of_pos A G hx hq hs hf hsat hp hj h).bridge hm hz
  rw [hb,card_empty] at ht
  exact (Nat.not_succ_le_zero _ ht)

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.openPrice_of_pos
#print axioms Reservations.Bands.Region.Schedule.PriceRun.unmarked_no_bridges
#print axioms Reservations.Bands.Region.Schedule.PriceRun.unmarked_short_paid
