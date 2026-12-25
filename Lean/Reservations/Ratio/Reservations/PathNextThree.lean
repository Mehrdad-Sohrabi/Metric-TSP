import Reservations.PathNextSingle
import Reservations.PathNextSeven

/-!
# §6.7. Necessary counts of single and paired owners for a positive gap
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

variable (M : q.MissBatch (B.heavy J) (q.portion P.tree J) J)

theorem batch_obstruction (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0) (hc : B.completionCap J < 1) :
    76*M.doubles.card + 160*(q.isolates J).card <
      48*M.singles.card + 160*M.owners.card ∧
    (M.doubles.card = 0 → 4 ≤ M.singles.card) := by
  have g := P.actual_rates A G M hx hq hs hsat hm
  have hn := M.free_nn hx
  have h₁ := mul_nonneg MissBatch.rate_constants.2.2.2 hn
  constructor
  · by_contra! he
    linarith only [h,g,hn,h₁,M.rates hx hq hc he,q.bridgeCreditAt_nn hx M.path.g.rel.1]
  intro hd
  by_contra! he
  have eq : M.singles = M.owners :=
    eq_of_subset_of_card_le M.single_sub (by have := M.parts; omega)
  have r := M.three_singles hx hq hc (by omega)
  rw [eq] at r
  have h₂ : (M.owners.card:ℝ) ≤ (q.isolates J).card := by exact_mod_cast M.count
  have h₃ : 0 ≤ (Column.R:ℝ)-1 := by linarith only [MissBatch.rate_constants.2.2.1]
  linarith only [h,g,h₁,r,mul_le_mul_of_nonneg_right h₂ h₃]

theorem batch_size (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0) (hc : B.completionCap J < 1)
    (b : q.Straight (B.heavy J) (q.portion P.tree J) J) :
    4 ≤ P.failures J ∧ 3 ≤ (q.isolates J).card := by
  obtain ⟨M⟩ := b.has_batch
  obtain ⟨he,hs₀⟩ := P.batch_obstruction A G M hx hq hs hsat h hm hc
  have hf : M.singles.card + 2*M.doubles.card ≤ P.failures J := M.lower
  have hp := M.count
  have ho := M.parts
  omega

theorem unmarked_four (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) (hm : (q.marked J).card = 0) :
    4 ≤ P.failures J ∧ (P.failures J ≤ 7 → 3 ≤ (q.isolates J).card) := by
  by_cases hh : P.failures J ≤ 7
  · obtain ⟨b,hc,_⟩ := P.small_straight A G hx hq hs hf hsat hp hj h hm hh
    obtain ⟨h₁,h₂⟩ := P.batch_size A G hx hq hs hsat h hm hc b
    exact ⟨h₁,fun _ => h₂⟩
  omega

theorem unmarked_three_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (hm : (q.marked J).card = 0)
    (h : P.failures J ≤ 3) : P.localGap A G J ≤ 0 :=
  le_of_not_gt fun hg => (P.unmarked_four A G hx hq hs hf hsat hp hj hg hm).1.not_gt
    (lt_of_le_of_lt h (by decide))

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.unmarked_three_paid
