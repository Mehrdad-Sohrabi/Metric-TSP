import Reservations.PathStar

/-!
# The component identities in (R1)
The retained edges A include all core adjacencies meeting a counted
terminal or ordinary vertex after heavy contractions. S adds the
star assignments to H, and T combines A and S.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical
set_option maxHeartbeats 1650000

variable {V : Type*} [DecidableEq V] {G H A S T : SimpleGraph V}
  {J U : Finset V}

def componentRank (H A : SimpleGraph V) (J : Finset V) :=
  ((clusters H J).card:ℤ)-(clusters A J).card

structure Layer (G H A S T : SimpleGraph V) (J U : Finset V) where
  core : Biconnected G J
  sub : U ⊆ J
  base : H ≤ A
  direct : A ≤ T
  star : S ≤ T
  lift : StarLift H S J U
  kept : Retains G A J U
  initial : SimpleOutside H J U
  before : SimpleOutside A J U
  middle : SimpleOutside S J U
  after : SimpleOutside T J U

namespace Layer
variable (g : Layer G H A S T J U)
include g

theorem first :
    componentRank H A J = (selected H J U).card -
      ((U.card:ℤ)-(unabsorbed H J U).card)+
      ((U.card:ℤ)-(unabsorbed A J U).card-(selected A J U).card) := by
  rw [componentRank,selected_card g.sub g.initial,selected_card g.sub g.before]
  omega

theorem second :
    componentRank S T J = (selected H J U).card +
      (((unabsorbed S J U).card:ℤ)-(unabsorbed T J U).card)-(selected T J U).card := by
  rw [componentRank,selected_card g.sub g.middle,selected_card g.sub g.after,g.lift.count]
  omega

theorem images (hu : 2 ≤ U.card) :
    (selected T J U).card ≤ (selected A J U).card ∧
    2*(selected A J U).card + (unabsorbed A J U).card ≤ U.card ∧
    (unabsorbed T J U).card ≤ (unabsorbed S J U).card :=
  ⟨selected_count_le g.direct J U,two_exits g.core g.kept g.sub hu,
    card_le_card (unabsorbed_subset g.star)⟩

theorem first_R1 (hu : 2 ≤ U.card) :
    2*((selected H J U).card:ℤ) ≤ componentRank H A J+componentRank S T J+
      ((U.card:ℤ)-(unabsorbed H J U).card) := by
  obtain ⟨h₁,h₂,h₃⟩ := g.images hu
  rw [g.first,g.second]
  omega

theorem second_R1 (hu : 2 ≤ U.card) (a : ℤ)
    (image : let n := ((selected H J U).card:ℤ)
             let j := (U.card:ℤ)-(unabsorbed H J U).card
             let w := componentRank H A J+componentRank S T J-2*n+j
             3*((selected T J U).card:ℤ) ≤ n+a+j+2*w) :
    let n := ((selected H J U).card:ℤ)
    let j := (U.card:ℤ)-(unabsorbed H J U).card
    let w := componentRank H A J+componentRank S T J-2*n+j
    0 ≤ w ∧ 2*n-a-j ≤ 3*componentRank S T J+2*w := by
  have h₁ := g.first_R1 hu
  have h₂ := g.second
  have h₃ := (g.images hu).2.2
  dsimp only at image ⊢
  omega

end Layer
end Reservations.Bands.Residual
