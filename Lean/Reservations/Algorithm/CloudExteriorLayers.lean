import Reservations.HitTour

/-! Sparse layer integration. For each child, zero preceding trials
contribute a rectangle of height A, and exactly one contributes a
rectangle of height min(A,B). Multiplying these by the factors of
later children produces a telescoping sum. Only successful children
advance the recursion. -/
namespace Reservations.Exterior.Code
open Finset
open scoped Classical
set_option maxHeartbeats 1200000

variable {X : Type} [DecidableEq X]

def later (L : List X) (u : X) := L.filter fun v => decide (L.idxOf u < L.idxOf v)

theorem later_head {u : X} {L : List X} (h : u ∉ L) : later (u::L) u = L := by
  rw [later,List.filter_cons_of_neg (by simp)]
  exact List.filter_eq_self.mpr fun v hv => by
    have ne : v ≠ u := fun e => h (e ▸ hv)
    simp [Ne.symm ne]

theorem later_tail {u v : X} {L : List X} (h : u ∉ L) (hv : v ∈ L) :
    later (u::L) v = later L v := by
  have ne : v ≠ u := fun e => h (e ▸ hv)
  rw [later,later,List.filter_cons_of_neg (by simp)]
  refine List.filter_congr ?_
  intro w hw
  have nw : w ≠ u := fun e => h (e ▸ hw)
  simp [Ne.symm ne,Ne.symm nw]

theorem later_sub (L : List X) (u : X) : later L u ⊆ L :=
  fun _ h => (List.mem_filter.mp h).1

theorem later_strict (L : List X) (u : X) : u ∉ later L u := by simp [later]

namespace Layers
noncomputable section

structure Grid (X : Type) where
  heights : Finset ℝ
  width : ℝ → ℝ
  positive : ∀ t ∈ heights, 0 < t
  exact : ∀ t ∈ heights, (∑ r ∈ heights, if r ≤ t then width r else 0) = t
  active : X → Prop
  price : X → Bool → ℝ
  rate : X → Bool → ℝ

def admits (y : Option ℝ) (r : ℝ) : Prop := ∀ a ∈ y, r ≤ a

def cap (y : Option ℝ) (r : ℝ) : ℝ := y.elim r (min r)

theorem cap_iff (y : Option ℝ) (r t : ℝ) : t ≤ cap y r ↔ admits y t ∧ t ≤ r := by
  cases y <;> simp [admits,cap,le_min_iff,and_comm]

namespace Grid
variable (G : Grid X)
def valid (y : Option ℝ) := ∀ r ∈ y, 0 < r → r ∈ G.heights
def covers (L : List X) := ∀ u ∈ L, ∀ b, 0 < G.price u b → G.price u b ∈ G.heights

theorem valid_cap {y : Option ℝ} (hy : G.valid y) {r : ℝ} (hr : 0 < r → r ∈ G.heights) :
    G.valid (some (cap y r)) := by
  intro a ha
  rw [Option.mem_def] at ha
  cases y with
  | none => cases ha; exact hr
  | some z =>
    cases ha
    by_cases h : r ≤ z
    · simpa [cap,min_eq_left h] using hr
    simpa [cap,min_eq_right (le_of_not_ge h)] using hy z (by simp)

def factor (u : X) (t : ℝ) : ℝ :=
  if G.active u then 1 - ∑ b, if t ≤ G.price u b then G.rate u b else 0 else 1

def product (L : List X) (t : ℝ) : ℝ := (L.map fun u => G.factor u t).prod

def integral (L : List X) (y : Option ℝ) : ℝ :=
  ∑ t ∈ G.heights, if admits y t then G.width t * (1 - G.product L t) else 0

theorem covered {z : ℝ} (h : G.valid (some z)) :
    (∑ t ∈ G.heights, if t ≤ z then G.width t else 0) = max 0 z := by
  by_cases hz : 0 < z
  · exact (G.exact _ (h _ (by simp) hz)).trans (max_eq_right hz.le).symm
  rw [max_eq_left (not_lt.mp hz)]
  exact sum_eq_zero fun t ht => if_neg (not_le.mpr ((not_lt.mp hz).trans_lt (G.positive t ht)))

def branch (L : List X) (y : Option ℝ) (u : X) : ℝ :=
  if G.active u then ∑ b, G.rate u b * (max 0 (cap y (G.price u b)) -
    G.integral L (some (cap y (G.price u b)))) else 0

theorem integral_cons (u : X) (L : List X) (y : Option ℝ) (hy : G.valid y)
    (hu : ∀ b, 0 < G.price u b → G.price u b ∈ G.heights) :
    G.integral (u::L) y = G.branch L y u + G.integral L y := by
  by_cases act : G.active u
  swap
  · simp [integral,branch,product,factor,act]
  rw [branch,if_pos act]
  have w (b : Bool) := G.covered (G.valid_cap hy (hu b))
  simp only [integral,← w,←sum_sub_distrib,mul_sum]
  rw [sum_comm,←sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have prod : G.product (u::L) t = G.factor u t * G.product L t := by simp [product]
  rw [prod,factor,if_pos act]
  have ad (r : ℝ) : admits (some (cap y r)) t ↔ admits y t ∧ t ≤ r := by
    simpa [admits] using cap_iff y r t
  simp only [Fintype.sum_bool,ad,cap_iff]
  by_cases hh : admits y t
  · by_cases ht : t ≤ G.price u true <;> by_cases hf : t ≤ G.price u false <;>
      simp only [hh,ht,hf,true_and,ite_true,ite_false] <;> ring
  · simp [hh]

theorem integral_eq (L : List X) (nd : L.Nodup) (h : G.covers L) (y : Option ℝ)
    (hy : G.valid y) :
    G.integral L y = (L.map fun u => G.branch (later L u) y u).sum := by
  induction L with
  | nil => simp [integral,product]
  | cons u L ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    rw [G.integral_cons u L y hy (h u (List.mem_cons_self ..)),
      ih nd (fun v hv => h v (List.mem_cons_of_mem _ hv)),List.map_cons,List.sum_cons,later_head ne]
    congr 2
    exact List.map_congr_left fun v hv => by rw [later_tail ne hv]

end Grid
end
end Layers
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.Layers.Grid.integral_eq
