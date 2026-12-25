import Reservations.PathNextTwos

/-!
# §6.7. Exactly two isolates in an unmarked block

Only two pairs, zero skipped strings, eight missed tests and no
terminal contacts can remain. The available completion is below 0.148.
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

theorem unmarked_two_only (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J)
    (hm : (q.marked J).card = 0) (hi : (q.isolates J).card = 2) :
    (q.terminals J).card = 6 ∧ (q.heavyClasses (B.heavy J) J).card = 2 ∧
      q.cycles J = 0 ∧ P.failures J = 8 ∧ P.terminalCount J = 0 ∧ B.completionCap J < 0.148 := by
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have rel := r.prior.shape.support.shape.focused.rel
  have hb := (mem_filter.mp hj).1
  have d := r.data
  unfold liveData at d
  rw [hm,hi] at d
  obtain ⟨hk,ht,_,hfour,_,he,hf',hF,hL,_,_,hc,hQ,h₀,h₁,h₂⟩ := d
  simp only [shiftedMarks,min_eq_left (Nat.zero_le _),Nat.mul_zero,Nat.add_zero] at h₀ h₁ h₂
  have hinner := P.unmarked_needs_inner A G hx hq hs hf hsat hp hj h hm
  have hu := q.unbroken_count rel (B.basis _ hb) (q.portion_forest A.tree hb)
    (B.fixed_on A.extendsFixed hb)
  have hd := P.dormant_count A hx hq rel hinner
  have hn : (q.terminals J).card ≠ 4 := by
    intro four
    have hg := P.two_poles_pending A G hx hq hs hf hsat hp hj h hm (by omega)
    have := hg.three
    omega
  let a := (q.terminals J).card - 2 - 2*(q.heavyClasses (B.heavy J) J).card
  let u := (q.heavyClasses (B.heavy J) J).card-1
  have pair (ha : a=0) : P.failures J + P.terminalCount J ≤ q.cycles J+4*u+4 := by
    have h := P.pair_joint A hx hq rel (by omega) (by unfold a at ha;omega)
    rw [hi] at h
    exact h
  have short (ha : a+u=1) (hz : 1 ≤ q.cycles J) :
      P.failures J+(a+2*u+2)+P.terminalCount J ≤ q.cycles J+2*(a+u+1)+4*u+4 := by
    dsimp [a,u] at ha ⊢
    have h := P.two_unbroken_joint A hx hq rel (by omega) hinner hz (by omega)
    omega
  obtain ⟨ha,hu',hz,hf₈,hs₀⟩ := plain_two_limits (a:=a) (u:=u)
    (s:=P.terminalCount J) (F:=P.failures J) (z:=q.cycles J)
    (L:=liveCount B J) (Q:=chargedCount B J) he
    (by dsimp [a,u];omega) (by dsimp [a,u];omega) hL (by dsimp [a,u];omega) hc hQ
    (by dsimp [a,u];omega) (by dsimp [a,u];omega) (by dsimp [a,u];omega)
    (by dsimp [a,u];omega) pair short
  unfold a at ha
  unfold u at hu'
  have hclass : (q.heavyClasses (B.heavy J) J).card = 2 := by omega
  refine ⟨by omega,hclass,hz,hf₈,hs₀,?_⟩
  have hv := P.uncovered_cost A G hx hq hs hf hsat rel h hm
  rw [hi,hclass,hf₈,Nat.cast_ofNat,Nat.cast_ofNat] at hv
  have h₃ : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast q.spare_nn hj (B.basis J hb) (q.relevant_two rel)
  linarith only [hv,h₃,mul_nonneg qe_nonneg (q.hard_nn hx J),P.second_le A hx rel]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.unmarked_two_only
