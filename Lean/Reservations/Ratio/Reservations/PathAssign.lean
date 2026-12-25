import Reservations.PathDiagram

/-!
# From actual numerical data to an optimization problem
No input score, bonus or penalty is required. A single set of labels
and the positions determine the full weighted conflict graph.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open Finset Classical
set_option maxHeartbeats 1800000

variable {P : Problem} {L : Layout P}

structure Data (L : Layout P) where
  w : P.Vertex → ℝ
  tag : ℕ → ℝ
  price : P.Soft → ℝ
  mass : P.Soft → ℝ
  connect : ℕ → ℕ → ℝ
  w_range : ∀ i, 0 ≤ w i ∧ w i ≤ fh
  mass_nn : ∀ e, 0 ≤ mass e
  tag_range : ∀ j, 0 ≤ tag j ∧ tag j ≤ ρ
  price_range : ∀ e, 0 ≤ price e ∧ price e ≤ ρ
  connect_range : ∀ i j, 0 ≤ connect i j ∧ connect i j ≤ ρ
  symmetric : ∀ i j, connect i j = connect j i
  self : ∀ i, connect i i = 0
  contracted : ∀ i j, P.hard i j → ∀ k, connect i k = connect j k

namespace Data
variable (d : Data L)

def benefit (i : P.Vertex) := bonus (d.w i) (bonusRate L d.tag d.price i)
def score (i : P.Vertex) := test (d.w i) (d.tag (L.slot i.val)) (bonusRate L d.tag d.price i)
def fee (e : P.Soft) := μ*d.mass e + if d.price e = minimum d.price (L.owner e) then
  d.benefit (L.owner e) else 0

theorem benefit_nn (i : P.Vertex) : 0 ≤ d.benefit i :=
  mul_nonneg (sub_nonneg.mpr ((d.w_range _).2.trans fh_lt.le)) (le_max_left _ _)

theorem score_nn (i : P.Vertex) : 0 ≤ d.score i :=
  add_nonneg (mul_nonneg (add_nonneg zero_le_one (d.tag_range _).1) (d.w_range _).1)
    (d.benefit_nn _)

theorem fee_nn (e : P.Soft) : 0 ≤ d.fee e := by
  have h : 0 ≤ μ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.mu)
  exact add_nonneg (mul_nonneg h (d.mass_nn _))
    (by split; exact d.benefit_nn _; exact le_rfl)

def problem : Problem where
  vertices := P.vertices
  edge := P.edge
  outer := P.outer
  hard := P.hard
  sub := P.sub
  symmetric := P.symmetric
  weight := fun i => if h : i ∈ P.vertices then d.score ⟨i,h⟩ else 0
  penalty := fun i j => if h : (i,j) ∈ P.soft then d.fee ⟨(i,j),h⟩ else 0
  weight_nn := by
    intro i hi
    rw [dite_eq_left hi]
    exact d.score_nn _
  penalty_nn := by
    intro i hi j hj
    split
    · exact d.fee_nn _
    exact le_rfl

def layout : Layout d.problem where
  next := L.next
  targets := L.targets
  adjacent := L.adjacent
  points := L.points
  hard := L.hard
  soft := L.soft
  avoids := L.avoids
  inside := L.inside

def tags : Tags d.layout where
  w := d.w
  tag := d.tag
  price := d.price
  mass := d.mass
  connect := d.connect
  w_range := d.w_range
  tag_range := d.tag_range
  price_range := d.price_range
  connect_range := d.connect_range
  symmetric := d.symmetric
  self := d.self
  contracted := d.contracted
  weight := by
    intro i
    change (if h : i.val ∈ P.vertices then d.score ⟨i.val,h⟩ else 0) = _
    exact dite_eq_left (show i.val ∈ P.vertices from i.property)
  penalty := by
    intro e
    change (if h : e.val ∈ P.soft then d.fee ⟨e.val,h⟩ else 0) = _
    exact dite_eq_left (show e.val ∈ P.soft from e.property)

def line {n : ℕ} (B : Line L n) : Line d.layout n where
  cell := B.cell
  fixed := B.fixed
  positions := B.positions
  label := B.label
  pieces := B.pieces
  disjoint := B.disjoint
  links := B.links
  interior := B.interior
  path := B.path

end Data
end Reservations.Paths.Polygon.Problem
