import Reservations.ManuscriptNearest

/-!
# Rows for the descending projection of §13

Keep the original marks. Adjoin the represented sums specified in the
unrepresented case. For a single mark a represented partner sum is
needed only for an opposite test at that partner. Additional rows can encode supplementary
tests. The geometric obligation is to realize the first outward bridges
and their two spans for these lists.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Classical
set_option maxHeartbeats 1300000
variable {I J A : Type} [AddCommGroup A] [Module F A]
    (D : System I J A)

def testRows (del : J → Bool) (aux : Set A) : Set A := {a |
    (∃ j, a = D.mark j) ∨
    (D.Represented a ∧ ∃ j m, ¬D.Represented (D.mark j) ∧
      D.Top (D.ht m) (D.mark j) ∧ a = D.mark j + D.value m (del m)) ∨
    a ∈ aux }

structure Projection where
  del : J → Bool
  aux : Set A
  paths : ∀ j ds, D.Outward (D.testRows del aux) j ds
  lone : ∀ (j m k : J) (u a : Bool), D.ht k < D.ht m →
    D.mark j = D.value m u + D.value k a → ¬D.Double j →
    ∀ b, D.value m (!u) ∈ (paths j b).tests →
    D.Represented (D.mark m + D.value k a) → D.mark m + D.value k a ∈ D.testRows del aux

namespace Projection
variable {D} (P : D.Projection)

def descend : D.Descending where
  H := D.testRows P.del P.aux
  marks j := .inl ⟨j,rfl⟩
  red j b := (P.paths j b).tests
  red_two j b := (P.paths j b).two
  red_opp j b := (P.paths j b).lower
  reduce j b := (P.paths j b).reduce
  lone := P.lone
  empty j hn m ht := ⟨P.del m,fun hr => .inr (.inl ⟨hr,j,m,hn,ht,rfl⟩)⟩

end Projection
end Reservations.Selection.System
