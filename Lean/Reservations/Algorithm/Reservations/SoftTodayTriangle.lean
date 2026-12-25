import Reservations.SoftTodayFees

/-!
# Costs on a triangle of positive tests

At a middle witness the edge from its predecessor is hard. The other
end of that edge has the middle witness as its successor. The two
remaining edges have equal connection prices. In the two-hard-edge
case that common price is zero. The argument only uses these local
properties, so the names of the vertices are immaterial.
-/
noncomputable section
namespace Reservations.Paths.Coupling.Table
open Finset Classical Polygon.Problem
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {W : Finset V} {G H : V → V → Prop}
  (q : Table W G H) {i j k : V}

def Role (i j k : V) : Prop :=
  (q.bill j).retained ∧ (q.bill i).a = (q.bill j).p ∧
  H i j ∧ ¬H i k ∧ (q.bill i).a-(q.bill i).b ≤ q.π i k

structure Triangles : Prop where
  contracted : ∀ i ∈ W, ∀ j ∈ W, H i j → ∀ k ∈ W, q.y i k = q.y j k
  zero : ∀ i ∈ W, ∀ j ∈ W, H i j → q.y i j = 0
  cases : ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ W, G i j → G i k → G j k →
    q.Role i j k ∨ q.Role j i k ∨ q.Role k j i ∨
    q.Role j k i ∨ q.Role i k j ∨ q.Role k i j

theorem role_bound (h : q.Triangles) (hi : i ∈ W) (hj : j ∈ W) (hk : k ∈ W)
    (ij : G i j) (ik : G i k) (jk : G j k) (role : q.Role i j k) :
    (q.bill i).prob + (q.bill j).prob + (q.bill k).prob ≤
      1 + (q.cap i j + q.cap i k + q.cap j k) := by
  obtain ⟨hm,he,hh,hs,le⟩ := role
  refine Ticket.triangle _ hm he ((mul_le_mul_of_nonneg_left le tau_nn).trans ?_)
  have hw := h.contracted _ hi _ hj hh _ hk
  rw [cap,cap,cap,ite_eq_left hh,ite_eq_right hs,zero_add]
  split
  next hard =>
    rw [hw,h.zero _ hj _ hk hard,unitH,sub_zero,abs_of_nonneg (q.price _ hi _ hk ik).1,
      ← tau_eq,add_mul,add_zero]
  rw [← hw,unitH,unitH,← tau_eq]
  exact Triangle.chord_pair delta_nn delta_le (q.price _ hj _ hk jk).1

theorem all_triangles (h : q.Triangles) (gs : ∀ {a b}, G a b → G b a)
    (hs : ∀ {a b}, H a b → H b a)
    (hi : i ∈ W) (hj : j ∈ W) (hk : k ∈ W)
    (ij : G i j) (ik : G i k) (jk : G j k) :
    (q.bill i).prob + (q.bill j).prob + (q.bill k).prob ≤
      1 + (q.cap i j + q.cap i k + q.cap j k) := by
  have ji := q.cap_symm hs hj hi (gs ij)
  have ki := q.cap_symm hs hk hi (gs ik)
  have kj := q.cap_symm hs hk hj (gs jk)
  rcases h.cases _ hi _ hj _ hk ij ik jk with a|a|a|a|a|a
  · exact q.role_bound h hi hj hk ij ik jk a
  · linarith only [q.role_bound h hj hi hk (gs ij) jk ik a,ji]
  · linarith only [q.role_bound h hk hj hi (gs jk) (gs ik) (gs ij) a,kj,ki,ji]
  · linarith only [q.role_bound h hj hk hi jk (gs ij) (gs ik) a,ji,ki]
  · linarith only [q.role_bound h hi hk hj ik ij (gs jk) a,kj]
  linarith only [q.role_bound h hk hi hj (gs ik) (gs jk) ij a,ki,kj]

def rates (h : q.Triangles) (gs : ∀ {a b}, G a b → G b a)
    (loop : ∀ a, ¬G a a) (hs : ∀ {a b}, H a b → H b a) : Rates W G where
  x := fun i => (q.bill i).prob
  H := q.cap
  range := fun i => (q.bill i).range
  sym := gs
  loop := loop
  nn := fun _ ha _ hb => q.cap_nn ha hb
  fee := fun _ ha _ hb => q.cap_symm hs ha hb
  triangle := fun _ ha _ hb _ hc => q.all_triangles h gs hs ha hb hc

end Reservations.Paths.Coupling.Table
#print axioms Reservations.Paths.Coupling.Table.rates
