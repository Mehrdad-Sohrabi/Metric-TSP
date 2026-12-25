import Reservations.PathAdvanceRouteIncidence

/-!
# The price comparison after counting ordinary neighbors of charged fans

Every positive unmarked acyclic block needs at least twenty-four ordinary
vertices outside the claimant set. In the single-tree case at least
145 are required. Also retain the corresponding inequality
with the actual local gap.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Paths.Global Exposure
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)


def incidenceRestriction (J : Finset (Piece n)) : Prop :=
  ∀ N : q.BranchBatch (B.heavy J) (q.portion P.tree J) J, (q.marked J).card = 0 →
    let o := ((J ∩ q.ordinary) \ N.claimants).card
    (N.chargedFans.Nonempty → 11*N.chargedFans.card + 2 ≤ o) ∧
    (q.cycles J = 0 →
      24 ≤ o ∧ ((q.heavyClasses (B.heavy J) J).card = 1 → 145 ≤ o) ∧
      11*(P.localGap A G J - q.cutDeficit J + 0.595*(q.spare (B.heavy J) J:ℝ) +
        0.074*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1)) + 0.098 ≤ 0.049*(o:ℝ))

theorem incidence_positive (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (pos : 0 < P.shortfall A G J) :
    P.incidenceRestriction A G J := by
  intro N hm
  dsimp only
  refine ⟨N.charged_spread hm,?_⟩
  intro hz
  have no : (q.marked J \ q.isolates J).card = 0 := by
    simp [card_eq_zero.mp hm]
  obtain ⟨lim,_,_,test⟩ := P.route_positive A G N hx hq hs hf hsat hp pos
  obtain ⟨two,one⟩ := test hz no
  have spread := N.charged_spread hm (card_pos.mp (by omega))
  refine ⟨by omega,fun eq => ?_,?_⟩
  · have many := one eq
    omega
  have count : 11*(N.chargedFans.card:ℝ) + 2 ≤ (((J ∩ q.ordinary) \ N.claimants).card:ℝ) :=
    by exact_mod_cast spread
  rw [routeCeiling,no,hz,Nat.cast_zero] at lim
  have nn := Nat.cast_nonneg (α:=ℝ) (q.isolates J ∩ q.marked J).card
  linarith only [lim,count,nn]

end Reservations.Bands.Region.Schedule.PriceRun

namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Residual Paths.Graphic Paths.Global
set_option maxHeartbeats 4700000
set_option maxRecDepth 8192

namespace Manuscript
open Grid Grid.PriceFamily Grid.PriceFamily.Played Grid.PriceFamily.Played.Tracking

def IncidencePriceComparison : Prop :=
  ∀ {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (L : D.Schedules hx), 88 < n+1 → ∀ hc : IsMetric c, lpCost c x = 1 →
    ∀ K : Labels (n+1), IsKruskal (-c) K →
    L.rootReserve hc (Fin.last n) < 0.086 * (∑ e ∈ K, Grid.basePrice D.u (c e)) →
    (∀ R, (L.localPlan R).Full) → ∀ T, Bands.Greedy L.priorityKey T →
    ∀ W : Schedules.Realized L T, ∀ P : PriceFamily L (L.quoted (paperChords L)),
      (∀ R, (P.search R).Bound) →
      P.guaranteedPrice hc (Fin.last n) K W < (∑ e ∈ K, c e) + lpCost c x / 2 →
      ∀ (a : Played P W) (t : a.Tracking),
      t.BidStrategy →
      (Column.v:ℝ)*L.rootReserve hc (Fin.last n) + P.rankCredit < a.shortfallTotal →
      a.signedReserve K hc (Fin.last n) < a.shortfallTotal →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).incidenceRestriction (a.dirs R) (a.pairs.earlier R) J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).routeRestriction J) →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).busyTest J ∧ (P.search R).fanTest J) →
      7.507 < a.circuitLoad →
      150140 < a.circuitUnitsTotal →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        0 < (P.search R).circuitCount (a.dirs R) (a.pairs.earlier R) J) →
      7.507 < a.splitLoad →
      30028 < a.splitUnitsTotal →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        0 < (P.search R).cutCount (a.dirs R) (a.pairs.earlier R) J) →
      7.507 < a.ticketLoad →
      7507 < 53*a.offPathCount + 418*a.cycleCountTotal →
      (a.cycleCountTotal = 0 → 142 ≤ a.offPathCount) →
      7.507 < a.branchLoad →
      (∀ R J, 0 < (P.search R).shortfall (a.dirs R) (a.pairs.earlier R) J →
        (P.search R).branchTest J) →
      7.507 < a.innerLoad →
      36 ≤ a.hardInnerCount →
      18 ≤ a.hardContactCount →
      7.507 < a.outerLoad →
      26 ≤ a.offPathCount →
      7.507 < a.uncoveredLoad →
        a.afterBridges ≤ t.retainedReserve K hc (Fin.last n)



theorem pathEstimates_of_incidence_price (price : IncidencePriceComparison) : PathEstimates := by
  apply pathEstimates_of_route_price
  intro n c x D hx L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  refine price L many hc unit K ht high full T hT W P hP costly a t hb shortfall cost
    ?_ route busy circuits total fees splitLoad splitUnits cuts tickets num ifzero branches tests inner
    count cont weighted outer large
  intro R J pos
  exact (P.search R).incidence_positive (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
    (a.funded R) (hb.saturated R) (hb.parallel R) pos

end Manuscript
end Reservations
#print axioms Reservations.Manuscript.pathEstimates_of_incidence_price
