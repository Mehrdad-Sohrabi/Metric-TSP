import Reservations.PathSmallConnected

/-!
# Applying the connected-block restrictions to a regional search
No bound on the number of vertices in an ordinary string is assumed.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 4200000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree)
include A

theorem failure_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    P.failures J ≤ 2*((q.terminals J).card-2+q.cycles J) := by
  have hb := (mem_filter.mp hj.1).1
  have h := P.order.priority hx hq J hb
  have ht := q.portion_forest A.tree hb
  have hk := B.fixed_on A.extendsFixed hb
  have h₁ := q.missed_count hj.1 h ht hk
  have h₂ := q.rank_excess hj h.1 ht hk
  have h₃ := q.relevant_two hj
  unfold failures
  omega

theorem connected_limits (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (ht : 3 ≤ (q.terminals J).card) (hn : ¬ P.contactProfile J) (hl : ¬ P.lowProfile J)
    (hp : (q.isolates J).card = 0) (hk : (q.heavyClasses (B.heavy J) J).card = 1) :
    ConnectedCases (q.terminals J).card (q.marked J).card (q.cycles J) (P.failures J) := by
  have hb := (mem_filter.mp hj.1).1
  have h := B.basis J hb
  have ht' := q.portion_forest A.tree hb
  have he := B.fixed_on A.extendsFixed hb
  have h₀ := q.completion_count hj.1 h ht' he
  have h₁ := q.rank_excess hj h ht' he
  have h₂ := P.inner_le_completions hj A
  have hd := P.dense_eq hx hq hj A
  have hd' : P.dense J = q.cycles J + 2*((q.terminals J).card-1) := by omega
  have hm := card_le_card (q.mark_terminal_base J)
  have htr : ¬ P.trialProfile J := fun h => hn (.inr (.inr h))
  rw [trialProfile,hp,hk,hd'] at htr
  rw [lowProfile,hp,hk] at hl
  refine connected_cases ht hm ?_ ?_ ((P.fails_le_dense J).trans_eq hd')
    (P.failure_limit A hx hq hj) hl htr
  · intro hall
    refine ⟨marked_rank hx hq hj (eq_of_subset_of_card_le (q.mark_terminal_base J) hall.ge).ge,?_⟩
    by_contra hodd
    have := q.odd_mark_bound hb (by omega)
    omega
  intro hem
  have := q.marked_string_bound hj hem
  omega

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.connected_limits
