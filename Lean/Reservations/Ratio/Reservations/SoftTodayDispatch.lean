import Reservations.SoftTodayOwner

/-!
# The discounted price comparison on a physical block

The score here is computed with the cost of the surviving repair label.
It is enough that this label cost no more than any label leading to an
admitted positive witness on a soft adjacency. Neither compatibility
of the simultaneous choices nor a triangle packing is an input.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.LocalPrices
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
open Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
set_option linter.unusedSectionVars false
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J W D : Finset (Piece n)}
  {i j : Piece n} (A : q.LocalPrices J W)

def gain (r : Piece n → Label n) (i : Piece n) :=
  max 0 (1+A.I.tag A.Q A.l i (A.t i)-c (r i)/R.price)

def legal (D : Finset (Piece n)) (r : Piece n → Label n) :=
  ∀ i ∈ D, ∀ j ∈ W, R.graph.Adj i j → ¬A.H.Adj i j →
    j ∉ D.filter (A.own i) → ∀ e ∈ betweenEdges i j, c (r i) ≤ c e

def value (D : Finset (Piece n)) (r : Piece n → Label n) (i : Piece n) :=
  test (A.w i) (A.I.tag A.Q A.l i (A.t i)) (A.gain r i) -
    μ * (∑ j ∈ D.filter (A.own i), pairSum x i j)

theorem permit (hx : x ∈ subtourLP n) (hq : q.Full)
    {chords : Labels q.final.card} {track : Vec n} {hn : ∀ b, 0 ≤ track b}
    (quote : A.Q = q.quotations chords track hn)
    {r : Piece n → Label n} (sub : D ⊆ W) (legal : A.legal D r) :
    (A.menu hx hq).Permitted D (A.gain r) := by
  intro i hi j hj adj soft pay
  obtain ⟨e,he,price⟩ := A.I.minimum chords track hn (A.final (sub hi)) (A.final hj) adj
  rw [← quote] at price
  have cost : c (r i)/R.price ≤ 1 + A.Q.basic (A.I.key i j) := by
    rw [div_le_iff₀ (show 0 < R.price from d.positive _),mul_comm]
    exact (legal i hi j hj adj soft pay e he).trans_eq price
  change A.I.tag A.Q A.l i (A.t i) - A.Q.basic (A.I.key i j) ≤ _
  exact le_trans (by linarith only [cost])
    (le_max_right (0:ℝ) (1+A.I.tag A.Q A.l i (A.t i)-c (r i)/R.price))

theorem dispatch (hx : x ∈ subtourLP n) (hq : q.Full)
    {chords : Labels q.final.card} {track : Vec n} {hn : ∀ b, 0 ≤ track b}
    (quote : A.Q = q.quotations chords track hn)
    {F L : Labels q.final.card} (sub : F ⊆ q.F)
    (included : ∀ i ∈ W, ∀ j ∈ W, A.own i j → A.I.key i j ∈ F ∩ A.Q.chord)
    (locked : ∀ i ∈ W, A.p i ∈ W → A.first i ∈ L) :
    ∃ D ⊆ W, Sparse A.H D ∧ ∀ r, A.legal D r →
      ζ*(∑ i ∈ W, A.w i) ≤ (∑ i ∈ W, A.previous i) + α*(∑ e ∈ L, A.margin e) +
        (∑ e ∈ F, Incidence.mass x q.U e * A.Q.discount A.g e) +
        (∑ i ∈ D, A.value D r i) := by
  obtain ⟨D,hD,sp,score⟩ := (A.menu hx hq).dispatch A.system A.cyclic A.sub A.tree
  refine ⟨D,hD,sp,?_⟩
  intro r legal
  have h := score (A.gain r) (A.permit hx hq quote hD legal) (fun _ _ => le_max_left ..)
  exact h.trans (add_le_add (add_le_add (A.credit_le hx hq L locked)
    (A.rebate_le hx hq F sub included)) le_rfl)

end Reservations.Bands.Region.Schedule.LocalPrices
#print axioms Reservations.Bands.Region.Schedule.LocalPrices.dispatch
