import Reservations.PathEarnedPremium
import Reservations.PathContactProfile

/-!
# Proposition 6.1 after all two-terminal and profile comparisons

The only local prices carried forward are in active blocks with at
least three terminals which fail all three contact tests. Each such
price retains its actual premium gap and its funded pressure credit.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Reservations.Bands.Residual Paths.Global
open Paths.Polygon.Problem (α ζ)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x}

namespace Bands.Region.Schedule.PriceRun
variable {R : d.Region} {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def pendingLocal (J : Finset (Piece n)) : Prop :=
  q.active J ∧ 3 ≤ (q.terminals J).card ∧ ¬P.contactProfile J

def unpaid := ∑ J ∈ q.cyclic.filter P.pendingLocal, P.remainingPrice A G J

theorem local_rest (hx : x ∈ subtourLP n) (hq : q.Full) (hS : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel) :
    (∑ J ∈ q.cyclic.filter (fun J => q.active J ∧ q.complex J), P.blockNet A G J) ≤
      P.unpaid A G + (∑ J ∈ q.cyclic, q.pressureCredit J) +
        (∑ J ∈ q.blocks.blocks, A.premiumGap G S.book P.labels J) / (Column.v:ℝ) := by
  have h₁ : (∑ J ∈ q.cyclic, P.xp A G J) ≤
      (∑ J ∈ q.blocks.blocks, A.premiumGap G S.book P.labels J) / (Column.v:ℝ) := by
    rw [sum_div]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ hj _ => P.xp_nn A G hx hq hf hj)
  refine le_trans ?_ (add_le_add le_rfl h₁)
  rw [unpaid,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun J hj => ?_
  have hx' := P.xp_nn A G hx hq hf (mem_filter.mp hj).1
  by_cases hold : q.active J ∧ q.complex J
  · rw [ite_eq_left hold]
    have hr : q.relevant J := ⟨hj,hold⟩
    by_cases hl : P.pendingLocal J
    · rw [ite_eq_left hl,remainingPrice]
      exact le_of_eq (by ring)
    rw [ite_eq_right hl]
    by_cases ht : (q.terminals J).card = 2
    · have h := P.two_terminal A G hx hq hS hf hsat hp hr ht
      unfold remainingPrice at h
      linarith only [h]
    have h : P.contactProfile J := by_contra fun hh => hl ⟨hold.1,
      by have := q.relevant_two hr; omega,hh⟩
    linarith only [P.contact_paid A G hx hq hS hsat hr h,hx']
  have hn : ¬P.pendingLocal J := fun h => hold ⟨h.1,.inl h.2.1⟩
  rw [ite_eq_right hold,ite_eq_right hn]
  exact add_nonneg (add_nonneg le_rfl (q.pressureCredit_nn _)) hx'

end Bands.Region.Schedule.PriceRun

namespace Grid.PriceFamily.Played
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {P : PriceFamily L (L.quoted (paperChords L))}
  (a : Played P W) (hc : IsMetric c) (r : Fin n)

def unpaid := ∑ R, R.price * (P.search R).unpaid (a.dirs R) (a.pairs.earlier R)

theorem collected (full : ∀ R, (L.localPlan R).Full)
    (hsat : ∀ R, (a.dirs R).Saturated) (hp : ∀ R, (a.dirs R).Parallel) :
    a.afterLocal + L.smallSupport ≤
      a.unpaid + (L.childE + wi*(L.HO + 2*rootCharge hc d r)) + a.premiums/(Column.v:ℝ) := by
  have h := sum_le_sum (s := univ) fun R _ => mul_le_mul_of_nonneg_left
    ((P.search R).local_rest (a.dirs R) (a.pairs.earlier R) hx (full R) (ordinary L R)
      (a.funded R) (hsat R) (hp R)) (show 0 ≤ R.price from (d.positive R.level).le)
  simp only [mul_add,sum_add_distrib,← mul_div_assoc,← sum_div] at h
  unfold afterLocal unpaid premiums PriceFamily.XP
  linarith only [h,L.pressure_funded hc r]

namespace Tracking
variable {a} (t : a.Tracking)

def invoice : Prop := t.signedGap + (Column.v:ℝ)*a.unpaid ≤
    ζ*a.editCost + P.chordSaving + α*P.middleTotal +
      (Column.v:ℝ)*(L.articulationDraw + L.smallSupport)

theorem priced_of_invoice (full : ∀ R, (L.localPlan R).Full) (h : t.Strategy)
    (hpay : t.invoice) : t.priced hc r := by
  have hp := mul_le_mul_of_nonneg_left (a.collected hc r full h.saturated h.parallel) v_pos.le
  rw [mul_add (Column.v:ℝ) (_ + _) (_ / _),mul_div_cancel₀ _ v_pos.ne'] at hp
  unfold invoice at hpay
  unfold priced freeLocal
  linarith only [hp,hpay]

theorem invoice_of_gaps (full : ∀ R, (L.localPlan R).Full) (h : t.Strategy)
    (hs : a.newNeed + (Column.v:ℝ)*a.unpaid ≤
      ζ*a.editCost + P.chordSaving + α*P.middleTotal +
        (Column.v:ℝ)*(L.articulationDraw + L.smallSupport)) : t.invoice :=
  (add_le_add (t.signedGap_le h.toStrong full) le_rfl).trans hs

end Tracking
end Grid.PriceFamily.Played
end Reservations
#print axioms Reservations.Grid.PriceFamily.Played.Tracking.priced_of_invoice
