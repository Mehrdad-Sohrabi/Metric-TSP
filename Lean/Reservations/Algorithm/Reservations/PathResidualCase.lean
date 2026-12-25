import Reservations.PathShortUnmarked

/-!
# Structural support of a positive local charge in Proposition 6.1
The remaining inequalities involve only the cases listed in ResidualCase.
In particular a connected heavy basis with no isolated terminals has
at most ten terminals, independently of the lengths of all strings.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
set_option maxHeartbeats 3900000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Region.Schedule.PriceRun
variable {R : d.Region} {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

structure ResidualCase (J : Finset (Piece n)) : Prop where
  focused : P.Focused J
  retained : ¬ P.retainedProfile J
  lengths : let e := (J ∩ q.ordinary).card-(q.strings J).card
            (q.terminals J).card ≤ 8+3*e ∧ (q.isolates J).card ≤ 4+3*e ∧ q.cycles J ≤ 5+3*e
  short : (q.marked J).card = 0 → (J ∩ q.ordinary).card = (q.strings J).card →
    (q.heavyClasses (B.heavy J) J).card = 1 ∧ 2 ≤ P.failures J ∧
      P.failures J ≤ q.cycles J+2 ∧
      (((q.terminals J).card = 4 ∧ (q.isolates J).card = 2 ∧ q.cycles J ≤ 1) ∨
      ((q.terminals J).card = 5 ∧ (q.isolates J).card = 3 ∧ q.cycles J = 1))
  three : (q.terminals J).card = 3 → (q.marked J).card = 0 →
    2*q.cycles J < (J ∩ q.ordinary).card

theorem residualCase_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hS : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J) : P.ResidualCase J := by
  have hfoc := P.focused_of_pos A G hx hq hS hf hsat hp hj h
  have hn := P.xp_nn A G hx hq hf (mem_filter.mp hj).1
  have hb := q.bridgeCreditAt_nn hx hj
  rw [localGap,ite_eq_left hfoc.rel.2] at h
  have hv : ¬P.retainedProfile J := by
    intro hh
    linarith only [h,hb,hn,P.retained_paid A G hx hq hS hsat hfoc.rel hh]
  refine ⟨hfoc,hv,P.focused_lengths A hx hq hfoc hv,
    P.focused_short_unmarked A hx hq hfoc hv,?_⟩
  intro ht hm
  obtain ⟨h₁,h₂,h₃⟩ := hfoc.three ht
  rw [retainedProfile,ht,hm,h₁,h₂] at hv
  unfold RetainedTest contactMarks at hv
  unfold ThreeCases at h₃
  omega

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily.Played.Tracking
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))} {a : Played P W} (t : a.Tracking)

theorem comparison_of_residual_cases (full : ∀ R, (L.localPlan R).Full)
    (h : t.Optimized)
    (gain : ∀ R J, J ∈ (L.localPlan R).blocks.blocks →
      (P.search R).uncovered (a.dirs R) (a.pairs.earlier R) J →
      (P.search R).sparseGap (a.dirs R) (a.pairs.earlier R) J ≤ 0)
    (price : ∀ R J, J ∈ (L.localPlan R).cyclic →
      (P.search R).ResidualCase J →
      (P.search R).localGap (a.dirs R) (a.pairs.earlier R) J ≤ 0) :
    a.comparison := by
  refine t.comparison_of_focused full h gain fun R J hj _ => le_of_not_gt fun hp => ?_
  exact hp.not_ge (price R J hj ((P.search R).residualCase_of_pos (a.dirs R)
    (a.pairs.earlier R) hx (full R) (ordinary L R) (a.funded R) (h.saturated R)
    (h.parallel R) hj hp))

end Grid.PriceFamily.Played.Tracking
end Reservations
#print axioms Reservations.Bands.Region.Schedule.PriceRun.residualCase_of_pos
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.comparison_of_residual_cases
