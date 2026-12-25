import Reservations.PathNextBalance

/-!
# §6.7. The first seven unmarked failure counts

At most seven failed prescriptions force the heavy part to be a path.
In this range the optimum completion has capped mass strictly below one.
At most two failures are paid by the simultaneous segment comparison.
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

theorem small_straight (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0) (hf₇ : P.failures J ≤ 7) :
    q.Straight (B.heavy J) (q.portion P.tree J) J ∧ B.completionCap J < 1 ∧
    160*(q.isolates J).card < 209*P.failures J ∧ P.failures J ≤ 2*(q.isolates J).card := by
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.prior.shape.support.shape.focused.rel
  have hd := r.data
  unfold liveData at hd
  have trial := hd.trial
  have ht := hd.ht
  have hk := hd.hk
  have hi := r.multiple
  rw [hm,shiftedMarks,min_eq_left (Nat.zero_le _)] at trial
  have g : q.TwoPoles J := ⟨hr,by omega,by omega⟩
  have hz := r.prior.shape.poles g
  have hb := (mem_filter.mp hj).1
  have single : (q.strings J).card = 1 := by rw [g.rank,hz]
  have hf₂ : P.failures J ≤ 2*(q.isolates J).card := by
    have h₁ := hd.contact
    rw [g.size,Nat.add_sub_cancel,hz,add_zero] at h₁
    exact (Nat.le_add_right _ _).trans h₁
  refine ⟨⟨g,single,B.basis J hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩,?_,
    by omega,hf₂⟩
  have hc := P.uncovered_cost A G hx hq hs hf hsat hr h hm
  have hi' : (P.failures J:ℝ) ≤ 2*((q.isolates J).card:ℝ) := by exact_mod_cast hf₂
  have hf' : (P.failures J:ℝ) ≤ 7 := by exact_mod_cast hf₇
  have h₀ : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast (q.spare_nn hj (B.basis J hb) (q.relevant_two hr))
  rw [g.components (B.basis J hb),Nat.cast_one] at hc
  linarith only [hc,hi',hf',h₀,mul_nonneg qe_nonneg (q.hard_nn hx J),P.second_le A hx hr]

theorem unmarked_three (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) (hm : (q.marked J).card = 0) :
    3 ≤ P.failures J := by
  by_contra! small
  obtain ⟨t,hc,hi,_⟩ := P.small_straight A G hx hq hs hf hsat hp hj h hm (by omega)
  have many := t.g.many
  have hf₂ : P.failures J = 2 := by omega
  have h₀ := P.positive_straight A G hx hq hs hf hsat t.g h hm
  rw [show (q.isolates J).card = 2 by omega,hf₂,Nat.cast_ofNat,
    RegionalDirections.blockBill,dite_eq_left hj] at h₀
  exact h₀.not_ge (t.pair_price (A.blocks J hj) G hx hq (hsat J hj) hf₂ hc)

theorem unmarked_two_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (hm : (q.marked J).card = 0)
    (h : P.failures J ≤ 2) : P.localGap A G J ≤ 0 :=
  le_of_not_gt fun hg => (P.unmarked_three A G hx hq hs hf hsat hp hj hg hm).not_gt
    (lt_of_le_of_lt h (by decide))

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.small_straight
#print axioms Reservations.Bands.Region.Schedule.PriceRun.unmarked_two_paid
