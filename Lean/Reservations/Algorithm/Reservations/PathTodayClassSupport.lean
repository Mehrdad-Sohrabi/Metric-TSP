import Reservations.PathTodayClassPressure
import Reservations.PathTodayClassArithmetic
import Reservations.PathTodayRemainder

/-!
# §6.7. Residuals in terms of marks and isolates

A positive debit on an unmarked block now requires an isolated
terminal, even when the heavy forest has several nontrivial components.
The result is uniform in the number and length of bridge strings.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4600000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def classHigh (J) :=
  ClassHighTest ((q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses (B.heavy J) J).card)
    (q.marked J).card (q.isolates J).card ((q.heavyClasses (B.heavy J) J).card-1)
    (q.cycles J) (P.failures J) (q.largeStrings (B.heavy J) J).card

def classMiddle (J) :=
  ClassMiddleTest ((q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses (B.heavy J) J).card)
    (q.marked J).card (q.isolates J).card ((q.heavyClasses (B.heavy J) J).card-1)
    (q.cycles J) (P.failures J) (q.largeStrings (B.heavy J) J).card

theorem class_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (ht : 3 ≤ (q.terminals J).card)
    (h : P.classHigh J ∨ P.classMiddle J) : P.blockNet A G J ≤ q.pressureCredit J := by
  let a := (q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses (B.heavy J) J).card
  let u := (q.heavyClasses (B.heavy J) J).card-1
  let L := (q.largeStrings (B.heavy J) J).card
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have hp := q.classes_bound hj.1 (B.basis _ (mem_filter.mp hj.1).1) (q.rim_two hj)
  have ha : (a:ℝ) = (q.spare (B.heavy J) J:ℝ) := by
    unfold a spare
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hu : (u:ℝ) = ((q.heavyClasses (B.heavy J) J).card:ℝ)-1 := by
    unfold u
    rw [Nat.cast_sub hk,Nat.cast_one]
  have hc : residualMarks B J ≤ ((q.marked J).card:ℝ) := min_le_left _ _
  have hn := q.direct_nonneg hx hq hj.1
  rcases h with h|h
  · have h₁ : 209*(P.failures J:ℝ)+365*((q.marked J).card:ℝ)+334*(L:ℝ)+158 ≤
        160*((q.isolates J).card:ℝ)+1032*(a:ℝ)+1046*(u:ℝ)+489*(q.cycles J:ℝ) := by
      unfold classHigh ClassHighTest at h
      exact_mod_cast h
    rw [ha,hu] at h₁
    unfold L at h₁
    linarith only [h₁,hc,hn,P.class_high A G hx hq hs hsat hj ht]
  have h₁ : 209*(P.failures J:ℝ)+365*((q.marked J).card:ℝ)+96*(L:ℝ)+
      44*((a:ℝ)+(u:ℝ)+1) ≤ 160*((q.isolates J).card:ℝ)+1160*(a:ℝ)+1204*(u:ℝ)+
      218*(q.cycles J:ℝ) := by
    unfold classMiddle ClassMiddleTest at h
    exact_mod_cast h
  rw [ha,hu] at h₁
  unfold L at h₁
  linarith only [h₁,hc,hn,P.class_middle A G hx hq hs hsat hj ht]

structure ClassRemainder (J : Finset (Piece n)) : Prop where
  shape : P.OpenPrice J
  outside : ¬ (P.classHigh J ∨ P.classMiddle J)
  bounds : let t := (q.terminals J).card
           let m := (q.marked J).card
           let p := (q.isolates J).card
           let u := (q.heavyClasses (B.heavy J) J).card-1
           let z := q.cycles J
           52*u+23*z < 87*p+122*m+71 ∧
           u ≤ 2*p+3*m+1 ∧ t-p-2*(u+1) ≤ 2*p+3*m+2 ∧ z ≤ 4*p+6*m+3 ∧
           t ≤ 6*p+8*m+7
  isolate : (q.marked J).card = 0 → 1 ≤ (q.isolates J).card

theorem classRemainder_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : P.ClassRemainder J := by
  have r := P.openPrice_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.support.shape.focused.rel
  have ht := r.support.shape.focused.pending.2.1
  have hb := (mem_filter.mp hj).1
  have hh := P.order.priority hx hq J hb
  have hout : ¬ (P.classHigh J ∨ P.classMiddle J) := by
    intro hd
    have hn := P.xp_nn A G hx hq hf hb
    have he := q.bridgeCreditAt_nn hx hj
    rw [localGap,ite_eq_left hr.2] at h
    linarith only [h,he,hn,P.class_paid A G hx hq hs hsat hr ht hd]
  let a := (q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses (B.heavy J) J).card
  let u := (q.heavyClasses (B.heavy J) J).card-1
  let L := (q.largeStrings (B.heavy J) J).card
  have hk := q.classes_positive hr.2.1 (B.heavy J)
  have hc := q.classes_bound hj hh.1 (q.rim_two hr)
  have hL : L ≤ 2*a := q.largeStrings_bound hr hh (q.portion_forest A.tree hb)
    (B.fixed_on A.extendsFixed hb)
  have hL' : L ≤ a+u+1 := by
    have := card_le_card (show q.largeStrings (B.heavy J) J ⊆ q.unbroken (B.heavy J) J from
      filter_subset _ _)
    rw [q.unbroken_count hr hh.1 (q.portion_forest A.tree hb) (B.fixed_on A.extendsFixed hb)] at this
    unfold a u L
    omega
  have he : (q.terminals J).card = a+(q.isolates J).card+2*u+2 := by unfold a u;omega
  have hF : P.failures J ≤ 2*(a+(q.isolates J).card+2*u+q.cycles J) := by
    have := P.failure_limit A hx hq hr
    omega
  refine ⟨r,hout,?_,?_⟩
  · have h₀ := (class_limits hF hL hL' (m:=(q.marked J).card)
      (fun h' => hout (.inl h'))).2.2
    dsimp only
    unfold a u at *
    omega
  intro hm
  by_contra! hpi
  have hi : (q.isolates J).card = 0 := by omega
  have hu : 1 ≤ u := by
    by_contra! hn
    have h₀ : (q.heavyClasses (B.heavy J) J).card = 1 := by unfold u at hn;omega
    exact h.not_ge (P.connected_unmarked_paid A G hx hq hs hf hsat hp hj hi h₀ hm)
  rw [hi] at hF
  have htr : ¬ P.trialProfile J := fun hc => r.support.shape.focused.pending.2.2 (.inr (.inr hc))
  have hc' : 1160*a+1204*u < 209*P.failures J := by
    rw [trialProfile,hi,hm] at htr
    unfold TrialTest contactMarks at htr
    unfold a u
    omega
  apply hout
  left
  unfold classHigh
  rw [hi,hm]
  unfold a at hF hL hL' hc'
  rw [hi] at hF hL hL' hc'
  exact class_unmarked hF hL hL' hu hc'

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.classRemainder_of_pos
