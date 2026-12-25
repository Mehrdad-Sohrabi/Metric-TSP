import Reservations.FirstGraph
import Reservations.Reduction

/-!
# A tour from the first price-vector estimate

This path uses the real-valued projection obtained from the two quotient
comparisons and a cut-feasible vector for the first comparison. The graph
indices remain the original occurrence, group and chord types.
-/
noncomputable section
namespace Reservations
open Finset TSPGap RecursiveTSP Cover Cover.CycleTree
open scoped Classical
set_option maxHeartbeats 1100000

/-- The signed projection on the rows of a physical system. Stating it through
this definition fixes the instances on the row type from the finiteness of the
indices, so that concrete purchased systems need no large instance search. -/
def Cover.CycleTree.Physical.SignedOK {n : ℕ} {I K E : Type} [Fintype I] [Fintype E]
    {G : Groups n I K} (A : Physical G E) (s : Physical.Sides (I := I) (n := n)) : Prop :=
  Projection (A.rows s) (mask column)

/-- The first price-vector bound gives the signed projection. -/
theorem Cover.CycleTree.Physical.signedOK_of_first {n : ℕ} {I K E : Type} [Fintype I]
    [Fintype E] {G : Groups n I K} (A : Physical G E) {s : Physical.Sides (I := I) (n := n)}
    {idx : A.Chord → ℕ} (o : CycleTree.Order A.basis s idx) (hs : Spans G Set.univ)
    (cut : A.Elementary s) (hd : A.basis.Deletable) (first : o.system.FirstTarget) :
    A.SignedOK s :=
  A.projection o hs cut hd first

/-- A physical graph with its checked geometric and price hypotheses.
The signed projection on its rows is the remaining input. It follows from the
first price-vector bound (`Physical.signedOK_of_first`) or from three covering
chord lists (`Physical.signedOK_of_triple`). -/
inductive SignedCoverInput {n : ℕ} (c : Vec n) (budget : ℝ) : Type 1 where
  | physical {I K E : Type} [Fintype I] [Fintype K] [Fintype E]
      {G : Groups n I K} (A : Physical G E)
      {s : Physical.Sides (I := I) (n := n)}
      (hl : G.Loopless) (hs : Spans G Set.univ) (hm : G.Cheapest c)
      (hmin : G.minimum c ≤ mu) (hw : A.basis.WallCertificate (Fin.last n))
      (cut : A.Elementary s) (price : p*G.physical c + (2-3*p)*G.minimum c ≤ budget)
      (proj : A.SignedOK s)

variable {n : ℕ} {c : Vec n} {budget : ℝ}

theorem SignedCoverInput.tour (a : SignedCoverInput c budget) (hn : 3 ≤ n)
    (hc : IsMetric c) : TourAt c (budget + (Column.debit:ℝ)) := by
  cases a with
  | @physical I K E _ _ _ G A s hl hs hm hmin hw cut price proj =>
    have hd := A.basis.deletable_of_walls _ hw
    have hp : Projection (A.rows s) (mask column) := proj
    have hf : A.basis.Fundamental (A.rows s) column := fundamental _ _ cut _
    have hx (j i) : column j ((A.rows s).mark i) =
        (column j ((A.rows s).left i) ^^ column j ((A.rows s).right i)) := at_mark _ _ _ _ _ _ _
    have hz := marks_ne_zero (A.rows s) column at_zero hx (A.basis.separates _ _ hd hf)
    obtain ⟨v,w,hw',cost⟩ := G.tour_of_projection c hn hc hl hs hm hmin (A.rows s)
      hz (mask column) (mask_zero column at_zero) (mask_mark _ _ hx)
      (G.even_mask _ _ (A.even hl hs cut)) hp
    have cp : (Column.debit:ℝ) = mu*(p-pHat) := by
      norm_num [Column.debit, Column.mu, Column.rho, Column.piHat, Column.p,
        Cover.mu, Cover.p, Cover.pHat]
    rw [cp]
    exact ⟨v,w,hw',cost.trans (add_le_add_left price _)⟩

theorem SignedCoverInput.cost (a : SignedCoverInput c budget) (hn : 3 ≤ n)
    (hc : IsMetric c) : tourOpt c ≤ budget + (Column.debit:ℝ) :=
  tourOpt_le hc (a.tour hn hc)

end Reservations
#print axioms Reservations.SignedCoverInput.tour
