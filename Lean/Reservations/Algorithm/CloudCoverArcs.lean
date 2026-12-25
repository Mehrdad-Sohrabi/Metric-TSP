import CloudCoverFlow
import Reservations.Hierarchy

/-! Local directed columns as source and inter-child capacities.
Reversed child adjacencies enforce the closure of a wall test. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical Cover
set_option maxHeartbeats 2350000
set_option maxRecDepth 8500
variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C]
  {adj : V → V → Prop} {arcs : C → Option (V × Option V)} {x : C → ℝ} {W D : Finset V}

def rootEdge (e : Option (V × Option V)) (j : V) : ℝ :=
  match e with
  | some (h,none) => if h = j then 1 else 0
  | _ => 0

def innerEdge (e : Option (V × Option V)) (D : Finset V) (i j : V) : ℝ :=
  match e with
  | some (h,some s) => if s = i then (if h = j then (if s ∈ D then 0 else 1) else 0) else 0
  | _ => 0

def required (D : Finset V) := 2 - (D.card:ℝ)

def roots (arcs : C → Option (V × Option V)) (x : C → ℝ) (j : V) :=
  ∑ c, rootEdge (arcs c) j * x c

def links (arcs : C → Option (V × Option V)) (x : C → ℝ) (D : Finset V) (i j : V) :=
  ∑ c, innerEdge (arcs c) D i j * x c

def supply (arcs : C → Option (V × Option V)) (x : C → ℝ) (D : Finset V) (j : V) :=
  roots arcs x j + if j ∈ D then required D else 0

def linkCap (adj : V → V → Prop) (arcs : C → Option (V × Option V)) (x : C → ℝ)
    (D : Finset V) (i j : V) :=
  links arcs x D i j + if adj j i ∧ i ∉ D then required D else 0

omit [Fintype V] in
theorem root_nn (hx : 0 ≤ x) (arcs : C → Option (V × Option V)) (j : V) :
    0 ≤ roots arcs x j := by
  refine sum_nonneg fun c _ => mul_nonneg ?_ (hx c)
  unfold rootEdge
  split
  · exact ite_nonneg zero_le_one le_rfl
  exact le_rfl

omit [Fintype V] in
theorem links_nn (hx : 0 ≤ x) (arcs : C → Option (V × Option V)) (D : Finset V)
    (i j : V) : 0 ≤ links arcs x D i j := by
  refine sum_nonneg fun c _ => mul_nonneg ?_ (hx c)
  unfold innerEdge
  split
  · exact ite_nonneg (ite_nonneg (ite_nonneg le_rfl zero_le_one) le_rfl) le_rfl
  exact le_rfl

omit [Fintype V] [DecidableEq V] in
theorem required_nn (hd : D.card ≤ 1) : 0 ≤ required D := by
  have : (D.card:ℝ) ≤ 1 := by exact_mod_cast hd
  unfold required
  linarith

theorem supply_nn (hx : 0 ≤ x) (hd : D.card ≤ 1) (j : V) :
    0 ≤ supply arcs x D j :=
  add_nonneg (root_nn hx _ _) (ite_nonneg (required_nn hd) le_rfl)

theorem linkCap_nn (hx : 0 ≤ x) (hd : D.card ≤ 1) (i j : V) :
    0 ≤ linkCap adj arcs x D i j :=
  add_nonneg (links_nn hx _ _ _ _) (ite_nonneg (required_nn hd) le_rfl)

theorem arc_crossing (e : Option (V × Option V)) (W D : Finset V) :
    crossing (rootEdge e) (innerEdge e D) W = Test.coeff e ⟨W,W ∪ D⟩ := by
  rcases e with _|⟨h,_|s⟩
  · simp [crossing,rootEdge,innerEdge,Test.coeff]
  · simp [crossing,rootEdge,innerEdge,Test.coeff,sum_ite_eq]
  by_cases hd : s ∈ D <;> by_cases hs : s ∈ W <;> by_cases hh : h ∈ W <;>
    simp [crossing,rootEdge,innerEdge,Test.coeff,sum_ite_eq,hd,hs,hh]

theorem true_crossing (arcs : C → Option (V × Option V)) (x : C → ℝ) (W D : Finset V) :
    crossing (roots arcs x) (links arcs x D) W =
      ∑ c, Test.coeff (arcs c) ⟨W,W ∪ D⟩ * x c := by
  simp only [←arc_crossing,crossing,roots,links,add_mul,sum_mul,sum_add_distrib]
  congr 1
  · exact sum_comm
  rw [sum_comm (s:=univ) (t:=Wᶜ)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem wall_crossing (closed : Test.Closed adj ⟨W,W ∪ D⟩) (dis : Disjoint W D) :
    crossing (supply arcs x D) (linkCap adj arcs x D) W =
      ∑ c, Test.coeff (arcs c) ⟨W,W ∪ D⟩ * x c := by
  rw [←true_crossing,crossing,crossing]
  congr 1
  · exact sum_congr rfl fun j hj => by rw [supply,ite_eq_right (disjoint_left.mp dis hj),add_zero]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have no : ¬(adj j i ∧ i ∉ D) := by
    intro h
    exact h.2 ((mem_union.mp (closed.near j hj i h.1)).resolve_left (mem_compl.mp hi))
  rw [linkCap,ite_eq_right no,add_zero]

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.wall_crossing
