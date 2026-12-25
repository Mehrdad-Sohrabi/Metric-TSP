import Reservations.PathMarkPrice

/-!
# Actual marks and heights at terminals
The full set of usable neighbors is used at a mark. If any triple
can be marked it is the whole set by the degree bound.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths
set_option maxHeartbeats 1900000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n} {J A : Finset (Piece n)}

def marked (J : Finset (Piece n)) :=
  J.filter fun U => U ∈ q.other ∧ q.loss U ≤ Incidence.paperPolicy.θ ∧
    (usable R.graph J U).card = 3 ∧ 0 < q.mark U (usable R.graph J U)

def isolate (J : Finset (Piece n)) (U : Piece n) :=
  Disjoint (usable R.graph J U) q.ordinary

def active (J : Finset (Piece n)) := (J ∩ q.ordinary).Nonempty

def height (J : Finset (Piece n)) (U : Piece n) :=
  if U ∈ q.marked J then
    ((Column.R:ℝ)*q.mark U (usable R.graph J U) +
      if q.active J ∧ q.isolate J U then (Paths.Price.ν:ℝ)*q.delta U (usable R.graph J U) else 0)/1.25
  else 0

theorem only_neighbors (hj : J ∈ q.cyclic) (hu : U ∈ J) (h : U ∈ q.other) :
    q.neighbors U ⊆ J := by
  have hn := (mem_filter.mp (mem_sdiff.mp h).1).2.2.1
  exact fun _ hv => q.blocks.absorb J (mem_filter.mp hj).1 _ hu hn _
    (q.neighbors_mem hv).1 (q.neighbors_mem hv).2

theorem mark_of_triple (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J) (h : U ∈ q.other) (hl : q.loss U ≤ Incidence.paperPolicy.θ)
    (ha : A ⊆ usable R.graph J U) (hc : A.card = 3) (hm : 0 < q.mark U A) :
    U ∈ q.marked J := by
  have he := (mem_filter.mp (mem_sdiff.mp h).1).2.2.2.2.1
  have hh := q.marked_degree hx hq (q.blocks.sub _ (mem_filter.mp hj).1)
    (mem_filter.mp hj).2 hu (q.only_neighbors hj hu h) he hl ha hc hm
  rw [marked,mem_filter,hh]
  exact ⟨hu,h,hl,hc,hm⟩

theorem mark_delta (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ q.marked J) : 0 < q.delta U (usable R.graph J U) := by
  obtain ⟨hu,h,hl,h3,_⟩ := mem_filter.mp hu
  have he := (mem_filter.mp (mem_sdiff.mp h).1).2.2.2.2.1
  exact (q.other_mass hx hq (q.blocks.sub _ (mem_filter.mp hj).1) (mem_filter.mp hj).2
    hu (q.only_neighbors hj hu h) he hl Subset.rfl h3).2

theorem mark_budget (U : Piece n) (A : Finset (Piece n)) :
    (Column.R:ℝ)*q.mark U A+(Column.R:ℝ)/(2*Column.theta)*q.delta U A ≤ Paths.Price.lp := by
  have hh : (Column.R:ℝ)*(3*Column.f-1+2*Column.theta)/(2*Column.theta) ≤ Paths.Price.lp := by
    have h := (Rat.cast_le (K := ℝ)).mpr Paths.Price.marks.1
    unfold Paths.Price.D₀ at h
    push_cast at h
    exact h
  have he : 2*(Column.theta:ℝ)*q.mark U A =
      3*(Column.f:ℝ)-1+2*Column.theta-q.delta U A := q.mark_eq _ _
  refine le_trans (le_of_eq ?_) hh
  have hp := Paths.Direct.theta_pos
  field_simp
  linarith only [congrArg ((Column.R:ℝ) * ·) he]

theorem height_bound (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ q.marked J) :
    0 ≤ q.height J U ∧ 1.25*q.height J U ≤ (Column.R:ℝ)*q.mark U (usable R.graph J U)+
      (Paths.Price.ν:ℝ)*q.delta U (usable R.graph J U) := by
  have hm := (mem_filter.mp hu).2.2.2.2
  have hh := q.mark_delta hx hq hj hu
  have hr := Paths.Global.r_pos
  have hν : 0 ≤ (Paths.Price.ν:ℝ) :=
    by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Paths.Price.ν)
  rw [height,ite_eq_left hu,mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  split
  · exact ⟨by positivity,le_rfl⟩
  exact ⟨by positivity,add_le_add le_rfl (mul_nonneg hν hh.le)⟩

end Reservations.Bands.Region.Schedule
