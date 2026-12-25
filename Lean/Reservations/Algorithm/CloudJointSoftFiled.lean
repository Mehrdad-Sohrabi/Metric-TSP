import CloudJointSoftTop
import CloudBlockRetail
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Turning the computed decisions into ordinary price records -/
noncomputable section
namespace Reservations.Paper.Basis.Retail
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule Residual Route SimpleGraph Paths.Graphic Paths.Search PriceRun
set_option maxHeartbeats 2200000
set_option maxRecDepth 9300
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Region.Schedule R R.children} {J : Finset (Piece n)} {U p t : Piece n}
  {B : q.BlockTrees} {S : q.PriceSeed} {P : PriceRun S B}
  {A : RegionalDirections B P.tree} {G : Edges n}
  {D : P.Decision A G J} {v : Quote}

theorem decision_standard (file : Filed (Alternative.ofDecision D) v)
    (h : R.price*P.improved A G J ≤ D.earned ∧
      R.price*P.bestOffer A G J + R.price*(Column.B:ℝ)*D.ends ≤ D.earned) :
    Standard P A G J v := by
  exact ⟨_,file,h.1,h.2,fun hn => D.unedited hn⟩

theorem noncyclic_standard (file : Filed (Alternative.ofDecision D) v)
    (hx : x ∈ subtourLP n) (hj : J ∉ q.cyclic)
    (hn : ¬(J ∩ A.edits G).Nonempty) (nonneg : 0 ≤ D.earned) :
    Standard P A G J v := by
  obtain ⟨a,b⟩ := P.soft_noncyclic A G hx hj hn
  apply decision_standard file
  rw [a,b,D.unedited hn,mul_zero,mul_zero,add_zero]
  exact ⟨nonneg,nonneg⟩

theorem ordinary_standard (file : Filed (Alternative.ofDecision D) v)
    (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hn : ¬(J ∩ A.edits G).Nonempty)
    {b : q.HardChoice (q.portion P.tree J) J} (r : b.Release)
    (opt : ∀ (b' : q.HardChoice (q.portion P.tree J) J) (r' : b'.Release),
      (∀ V ∈ b'.selected, Even (crossings V G)) → P.softScore r' ∅ ≤ P.softScore r ∅)
    (price : P.softScore r ∅ ≤ D.earned) : Standard P A G J v :=
  decision_standard file (P.soft_optimal_ordinary A G hx hj hn r opt D price)

theorem edited_standard (file : Filed (Alternative.ofDecision D) v)
    (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ A.edits G)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U p t)
    {y : q.EditJump (q.portion P.tree J) J U} (m : SoftEdit y G p t)
    (opt : ∀ m' : SoftEdit y G p t, P.softScore m'.r {U} ≤ P.softScore m.r {U})
    (price : R.price*(1-(Column.theta:ℝ)-Column.rho) + P.softScore m.r {U} ≤ D.earned)
    (won : P.AboveEdit G J U (D.earned - R.price*(Column.B:ℝ)*D.ends)) :
    Standard P A G J v :=
  decision_standard file (P.soft_optimal_edit A G hx hq ha hj hu a m opt D price won)

end Reservations.Paper.Basis.Retail
#print axioms Reservations.Paper.Basis.Retail.ordinary_standard
#print axioms Reservations.Paper.Basis.Retail.edited_standard
