import Reservations.PathRegionalSearch
import Reservations.PathPhysical

/-!
# Quoting each original label in the discounted search
The minimum capped price and the minimum base premium are formed from
all actual labels of the adjacency. No label need be picked beforehand.
-/
noncomputable section
namespace Reservations.Paths.Search
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph Polygon.Problem
set_option maxHeartbeats 1500000

variable {m n : ℕ} {F H : Labels m} {U : Fin m → Piece n} {x : Vec n} {stop : ℝ}

abbrev threshold : ℝ := Column.h

theorem threshold_pos : 0 < threshold :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) < Column.h)
theorem threshold_gap : threshold ≤ 1-η := by
  unfold threshold η
  exact_mod_cast (by decide +kernel : Column.h ≤ 1-Price.η)
theorem eta_nn : 0 ≤ η :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Price.η)
theorem eta_le : η ≤ 1/2 := by
  unfold η
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact_mod_cast (by decide +kernel : Price.η*2 ≤ (1:ℚ))
theorem eta_pos : 0 < 1-η := threshold_pos.trans_le threshold_gap
theorem mu_nn : 0 ≤ μ :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.mu)
theorem beta_eq : μ * β = η := by
  unfold μ β η
  exact_mod_cast (by decide +kernel : Column.mu * Price.β = Price.η)

def labels (U : Fin m → Piece n) : Label m → Labels n :=
  Sym2.lift ⟨fun i j => betweenEdges (U i) (U j),fun _ _ => Bands.Region.swap_between _ _⟩



structure Book (F : Labels m) (U : Fin m → Piece n) where
  a : Vec n
  u : Vec n
  chord : Labels m
  range : ∀ e ∈ F, ∀ b ∈ labels U e, 0 ≤ a b ∧ a b ≤ ρ ∧ 0 ≤ u b
  apart : ∀ i j, s(i,j) ∈ F → Disjoint (U i) (U j)
  exists_label : ∀ e ∈ F, (labels U e).Nonempty

namespace Book
variable (Q : Book F U) (H : Labels m) (stop : ℝ) {e : Label m}

include Q in
theorem sum_mass (x : Vec n) (he : e ∈ F) :
    ∑ b ∈ labels U e, x b = Incidence.mass x U e := by
  induction e using Sym2.ind
  exact sum_betweenEdges x (Q.apart _ _ he)

def raw (e : Label m) (b : Label n) :=
  if e ∈ Q.chord then (1-η)*Q.a b+Q.u b else Q.a b+Q.u b

def capped (e : Label m) :=
  insert stop ((labels U e).image (Q.raw e))

def rate (e : Label m) :=
  if e ∈ H then 0 else (Q.capped stop e).min' (insert_nonempty _ _)

def basic (e : Label m) :=
  (insert ρ ((labels U e).image Q.a)).min' (insert_nonempty _ _)

def available (x : Vec n) (e : Label m) :=
  ∑ b ∈ labels U e, x b*(Q.a b+Q.u b/threshold)

theorem basic_min {b} (hb : b ∈ labels U e) : Q.basic e ≤ Q.a b :=
  min'_le (insert ρ ((labels U e).image Q.a)) _ (mem_insert_of_mem (mem_image_of_mem Q.a hb))

theorem basic_range (he : e ∈ F) : 0 ≤ Q.basic e ∧ Q.basic e ≤ ρ := by
  refine ⟨le_min' _ _ 0 (fun b hb => ?_),min'_le _ _ (mem_insert_self _ _)⟩
  rcases mem_insert.mp hb with rfl|h
  · exact rho_nn
  obtain ⟨b,hb',rfl⟩ := mem_image.mp h
  exact (Q.range _ he _ hb').1

theorem basic_attained (he : e ∈ F) : ∃ b ∈ labels U e, Q.basic e = Q.a b := by
  have h : Q.basic e ∈ insert ρ ((labels U e).image Q.a) := min'_mem _ _
  rcases mem_insert.mp h with h|h
  · obtain ⟨b,hb⟩ := Q.exists_label _ he
    exact ⟨b,hb,le_antisymm (Q.basic_min hb) ((Q.range _ he _ hb).2.1.trans_eq h.symm)⟩
  obtain ⟨b,hb,h⟩ := mem_image.mp h
  exact ⟨b,hb,h.symm⟩

theorem raw_nn (he : e ∈ F) {b} (hb : b ∈ labels U e) : 0 ≤ Q.raw e b := by
  obtain ⟨ha,_,hu⟩ := Q.range _ he _ hb
  unfold raw
  split
  · exact add_nonneg (mul_nonneg eta_pos.le ha) hu
  exact add_nonneg ha hu

theorem rate_range (hs : 0 ≤ stop) (he : e ∈ F) : 0 ≤ Q.rate H stop e ∧ Q.rate H stop e ≤ stop := by
  unfold rate
  split
  · exact ⟨le_rfl,hs⟩
  refine ⟨le_min' _ _ 0 (fun b hb => ?_),min'_le _ _ (mem_insert_self _ _)⟩
  rcases mem_insert.mp hb with rfl|h
  · exact hs
  obtain ⟨b,hb',rfl⟩ := mem_image.mp h
  exact Q.raw_nn he hb'

theorem rate_bound (he : e ∈ F) {b} (hb : b ∈ labels U e) : Q.rate H stop e ≤ Q.raw e b := by
  unfold rate
  split
  · exact Q.raw_nn he hb
  exact min'_le (Q.capped stop e) (Q.raw e b) (mem_insert_of_mem (mem_image_of_mem (Q.raw e) hb))

theorem rate_attained (h : e ∉ H) (hs : Q.rate H stop e < stop) :
    ∃ b ∈ labels U e, Q.rate H stop e = Q.raw e b := by
  have h' : Q.rate H stop e ∈ Q.capped stop e := by rw [rate,ite_eq_right h]; exact min'_mem _ _
  obtain ⟨b,hb,hr⟩ := mem_image.mp ((mem_insert.mp h').resolve_left hs.ne)
  exact ⟨b,hb,hr.symm⟩

end Book
end Reservations.Paths.Search
