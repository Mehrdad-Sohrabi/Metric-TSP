import Reservations.PathQuotes

/-!
# The actual quotations on a grid region
The tracking term is a nonnegative surcharge. The first coordinate of
each label is the capped premium, the second is precisely its excess
over the upper band boundary plus tracking.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
open Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 1500000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {e : Label q.final.card} {b : Label n}

theorem adjacency_apart (i j : Fin q.final.card) (h : s(i,j) ∈ q.F) : Disjoint (q.U i) (q.U j) :=
  R.children_disjoint (q.final_sub (q.U_mem i)) (q.final_sub (q.U_mem j)) (q.mem_F.mp h).1

theorem label_lower (he : e ∈ q.F) (hb : b ∈ labels q.U e) : R.price ≤ c b := by
  induction e using Sym2.ind with
  | _ i j =>
    exact (R.mem_children.mp (q.final_sub (q.U_mem i))).1.price (q.adjacency_apart i j he) hb

theorem label_upper (he : e ∈ q.F) : ∃ b ∈ labels q.U e, c b < R.price*μ := by
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨b,hb⟩ := (q.mem_F.mp he).2
    obtain ⟨hb,h⟩ := mem_inter.mp hb
    refine ⟨b,hb,?_⟩
    have hu : c b < d.s (R.level+1) := (mem_filter.mp h).2
    rw [d.succ] at hu
    rw [price,mul_comm]
    have heq : μ = 1.07248769684326 := by norm_num [μ,Column.mu,Column.rho]
    rwa [heq]

variable (chords : Labels q.final.card) (t : Vec n) (ht : ∀ b, 0 ≤ t b)

def quotations (ht : ∀ b, 0 ≤ t b) : Book q.F q.U where
  a := fun b => min ρ (c b / R.price - 1)
  u := fun b => max 0 (c b / R.price - μ) + t b
  chord := chords
  range := by
    intro e he b hb
    have h : 0 < R.price := d.positive _
    refine ⟨le_min rho_nn (sub_nonneg.mpr ?_),min_le_left _ _,add_nonneg (le_max_left _ _) (ht b)⟩
    exact (one_le_div h).mpr (q.label_lower he hb)
  apart := q.adjacency_apart
  exists_label := by
    intro e he
    obtain ⟨b,hb,_⟩ := q.label_upper he
    exact ⟨b,hb⟩

theorem mu_eq : μ = 1+ρ := by unfold μ ρ Column.mu; push_cast; rfl

theorem label_price (b : Label n) :
    let Q := q.quotations chords t ht
    R.price*(1+Q.a b+Q.u b) = c b + R.price*t b := by
  have h : 0 < R.price := d.positive _
  change R.price*(1+min ρ (c b/R.price-1)+(max 0 (c b/R.price-μ)+t b)) = _
  rw [mu_eq]
  rcases le_total (c b/R.price-1) ρ with h'|h'
  · rw [min_eq_right h',max_eq_left (by linarith only [h'] : c b/R.price-(1+ρ) ≤ 0)]
    field_simp
    ring
  · rw [min_eq_left h',max_eq_right (by linarith only [h'] : 0 ≤ c b/R.price-(1+ρ))]
    field_simp
    ring

theorem label_cheapest (he : e ∈ q.F) :
    ∃ b ∈ labels q.U e, c b = R.price*(1+(q.quotations chords t ht).basic e) := by
  let Q := q.quotations chords t ht
  obtain ⟨b,hb,h⟩ := Q.basic_attained he
  obtain ⟨a,ha,hu⟩ := q.label_upper he
  have hp : 0 < R.price := d.positive _
  have ha' : Q.a a < ρ := by
    refine (min_le_right _ _).trans_lt ?_
    have h' := (div_lt_iff₀ hp).mpr (show c a < μ*R.price by rwa [mul_comm])
    rw [mu_eq] at h'
    linarith
  have hl : min ρ (c b/R.price-1) < ρ := h.symm.trans_lt ((Q.basic_min ha).trans_lt ha')
  have h' : Q.a b = c b/R.price-1 :=
    min_eq_right ((min_lt_iff.mp hl).resolve_left (lt_irrefl ρ)).le
  refine ⟨b,hb,?_⟩
  change c b = R.price*(1+Q.basic e)
  rw [h,h']
  field_simp
  ring

end Reservations.Bands.Region.Schedule
