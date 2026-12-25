import Reservations.PathTodayClassSupport
import Reservations.PathTodayLiveArithmetic
import Reservations.PathTodayLivePressure
import Reservations.SoftTodayThree

/-!
# §6.7. The remaining comparison needs two marks or isolates

The connected case is paid separately. With more than one heavy
component, the circuit and terminal-contact tests pay every block
with at most one mark or isolated terminal in total.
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

def terminalCount (J) := (q.terminalContacts (B.heavy J) (q.portion P.tree J) J).card

def liveData (J) :=
  LiveData (q.terminals J).card (q.marked J).card (q.isolates J).card
    (q.heavyClasses (B.heavy J) J).card (q.cycles J) (P.failures J) (P.innerFailures J)
    (P.terminalCount J) (liveCount B J) (chargedCount B J)

theorem live_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (hr : P.ClassRemainder J) (h : 0 < P.localGap A G J) :
    P.liveData J := by
  have r := hr.shape.support.shape.focused
  have ht := r.pending.2.1
  have hb := (mem_filter.mp hj).1
  have hh := P.order.priority hx hq J hb
  have ht' := q.portion_forest A.tree hb
  have hk' := B.fixed_on A.extendsFixed hb
  have hk := q.classes_positive r.rel.2.1 (B.heavy J)
  have hc := q.classes_bound hj hh.1 (q.rim_two r.rel)
  have hd : 2 ≤ (q.heavyClasses (B.heavy J) J).card + (q.isolates J).card := by
    by_contra! he
    exact h.not_ge (P.connected_full_paid A G hx hq hs hf hsat hp hj (by omega) (by omega))
  have h4 : 4 ≤ (q.terminals J).card := by
    by_contra! he
    obtain ⟨h₁,h₂,_⟩ := r.three (by omega)
    omega
  have hn := P.xp_nn A G hx hq hf hb
  have he := q.bridgeCreditAt_nn hx hj
  rw [localGap,ite_eq_left r.rel.2] at h
  have hg : q.pressureCredit J < P.blockNet A G J := by linarith only [h,he,hn]
  have htr : ¬ P.trialProfile J := fun hc => r.pending.2.2 (.inr (.inr hc))
  let a := (q.terminals J).card-(q.isolates J).card-2*(q.heavyClasses (B.heavy J) J).card
  let u := (q.heavyClasses (B.heavy J) J).card-1
  let w := shiftedMarks (q.terminals J).card (q.marked J).card (q.isolates J).card
    (q.heavyClasses (B.heavy J) J).card
  have ha : (a:ℝ) = (q.spare (B.heavy J) J:ℝ) := by
    unfold a spare
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hu : (u:ℝ) = ((q.heavyClasses (B.heavy J) J).card:ℝ)-1 := by
    unfold u
    rw [Nat.cast_sub hk,Nat.cast_one]
  have hw : (w:ℝ) = residualMarks B J := by
    have he : (↑(2+(q.marked J).card-(q.terminals J).card:ℕ):ℝ) = q.endPenalty J := by
      unfold endPenalty
      rcases le_total (q.terminals J).card (2+(q.marked J).card) with h|h
      · rw [Nat.cast_sub h,max_eq_right]
        · push_cast;ring
        · exact sub_nonneg.mpr (by exact_mod_cast h)
      rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left]
      exact sub_nonpos.mpr (by exact_mod_cast h)
    change ((min (q.marked J).card (a+u+(2+(q.marked J).card-(q.terminals J).card)):ℕ):ℝ) = _
    rw [Nat.cast_min,Nat.cast_add,Nat.cast_add,he,ha,hu,← add_sub_assoc]
    rfl
  have hd₀ := q.direct_nonneg hx hq hj
  refine ⟨hk,by omega,by omega,h4,card_le_card (q.mark_terminal_base J),?_,?_,?_,?_,?_,?_,
    min_le_left _ _,?_,?_,?_,?_⟩
  · have := q.completion_count hj hh.1 ht' hk'
    have := q.fewer_inner_missed hj hh.1 ht' hk'
    unfold terminalCount innerFailures
    omega
  · exact q.fewer_tests_missed r.rel hh ht' hk'
  · exact (P.fails_le_dense J).trans_eq (P.dense_eq hx hq r.rel A)
  · exact q.live_bound (q.circuit J) r.rel hh.1 ht' hk' hd
  · have hl := card_le_card (show (q.circuit J).liveStrings (B.heavy J) ⊆ q.unbroken
        (B.heavy J) J from filter_subset _ _)
    rw [q.unbroken_count r.rel hh.1 ht' hk'] at hl
    unfold liveCount
    omega
  · intro hz
    exact card_pos.mpr ((q.circuit J).live_exists r.rel hh hz)
  · exact (min_le_right _ _).trans (q.largeStrings_bound r.rel hh ht' hk')
  · exact lt_of_not_ge (fun he => htr (.inl he))
  · have h₁ : 160*((q.isolates J).card:ℝ)+1160*(a:ℝ)+1204*(u:ℝ)+
        63*((q.marked J).card:ℝ)+489*(q.cycles J:ℝ) <
        209*(P.failures J:ℝ)+428*(w:ℝ)+334*(chargedCount B J:ℝ)+158*(liveCount B J:ℝ) := by
      rw [ha,hu,hw]
      linarith only [hg,hd₀,P.live_high A G hx hq hs hsat r.rel ht]
    exact_mod_cast h₁
  have h₁ : 160*((q.isolates J).card:ℝ)+1160*(a:ℝ)+1204*(u:ℝ)+
      63*((q.marked J).card:ℝ)+218*(q.cycles J:ℝ) <
      209*(P.failures J:ℝ)+428*(w:ℝ)+96*(chargedCount B J:ℝ)+44*(liveCount B J:ℝ) := by
    rw [ha,hu,hw]
    linarith only [hg,hd₀,P.live_middle A G hx hq hs hsat r.rel ht]
  exact_mod_cast h₁

structure LiveRemainder (J : Finset (Piece n)) : Prop where
  prior : P.ClassRemainder J
  data : P.liveData J
  multiple : 2 ≤ (q.marked J).card+(q.isolates J).card

theorem liveRemainder_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : P.LiveRemainder J := by
  have r := P.classRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have e := P.live_of_pos A G hx hq hs hf hsat hp hj r h
  exact ⟨r,e,LiveData.multiple e⟩

theorem small_mark_isolate_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (hm : (q.marked J).card+(q.isolates J).card ≤ 1) :
    P.localGap A G J ≤ 0 := by
  by_contra! h
  have := (P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h).multiple
  omega

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.liveRemainder_of_pos
#print axioms Reservations.Bands.Region.Schedule.PriceRun.small_mark_isolate_paid
