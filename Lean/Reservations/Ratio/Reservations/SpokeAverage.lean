import Reservations.LogSpokes

/-!
# Choosing one common threshold for (S7)

The logarithmic law is represented by one point strictly inside each
event interval. Maximizing the available improvement over this finite
set suffices.
-/
noncomputable section
namespace Reservations.Spokes
open TSPGap Finset Classical PriceIntervals
set_option maxHeartbeats 1700000

variable {events : Finset ℝ} (P : Partition events)

theorem cell_bound {x : Cell} (hx : x ∈ P.cells) :
    0.046 ≤ cutoff x ∧ cutoff x ≤ 0.07204 := by
  have h := P.inside (by norm_num) hx
  exact ⟨(P.bounds x hx).1.trans h.1.le,h.2.le.trans (P.bounds x hx).2.2⟩

theorem choose_cell {s v b : ℝ} (D G : Cell → ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hd : ∀ x ∈ P.cells, 0 ≤ D x)
    (cover : (∑ x ∈ P.cells, width x*D x)/2 ≤ b)
    (a z F : ℝ)
    (claims : ∀ x ∈ P.cells, a*cutoff x+z ≤ 2.70*G x+F+penalty s v D x) :
    ∃ x ∈ P.cells, a*meanHeight+z ≤ 2.70*G x+F+budget s v b := by
  have hn : P.cells.Nonempty := by
    by_contra! h
    have eq := P.mean (by norm_num)
    rw [h,sum_empty] at eq
    norm_num at eq
  obtain ⟨x,hx,hmax⟩ := exists_max_image _ G hn
  refine ⟨x,hx,le_of_mul_le_mul_left ?_ pos⟩
  have point (t) (ht : t ∈ P.cells) :
      mass t*(a*cutoff t+z) ≤ mass t*((2.70*G x+F)+penalty s v D t) := by
    apply mul_le_mul_of_nonneg_left _ (P.positive (by norm_num) ht).le
    linarith only [claims t ht,hmax _ ht]
  have e := sum_le_sum point
  rw [mean_affine P] at e
  simp only [mul_add,sum_add_distrib] at e
  have total : (∑ x ∈ P.cells, mass x) = length := P.exact
  rw [← sum_mul,← sum_mul,total] at e
  linear_combination e + cost_bound P s v b D hs hv hd cover

open RecursiveTSP RecursiveTSP.Price Bands Bands.Schedules
variable {n : ℕ} {c x w : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {T : Finset (Label n)}

def scale (s : ℝ) := (1+(Column.u:ℝ))*s

def rate (L : d.Schedules hx) (s : ℝ) (I : Fin L.m → ℝ) (i : Fin L.m) :=
  2.70*scale s*((I i-1.101-Realized.componentFee L i)/0.734 -
    max 0 (((L.step i).increase (L.site i):ℝ)-1))

def fixed (L : d.Schedules hx) (s : ℝ) (i : Fin L.m) :=
  -2.70*scale s*((L.trial i).z+Bands.ratio)

def s7 (L : d.Schedules hx) (s : ℝ) (I : Fin L.m → ℝ) (i : Fin L.m) :=
  2.70*scale s*(meanHeight/0.734*(I i-1.101-Realized.componentFee L i) -
    Rows.toll L meanHeight i)

theorem s7_total (L : d.Schedules hx) (s : ℝ) (I : Fin L.m → ℝ) (sites : Finset (Fin L.m)) :
    (∑ i ∈ sites, s7 L s I i) = (∑ i ∈ sites, rate L s I i)*meanHeight +
      ∑ i ∈ sites, fixed L s i := by
  rw [sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold s7 rate fixed Rows.toll; ring

theorem row_affine {k : ℕ} {h s : ℝ}
    {N : Network (Fin L.m × Piece n) (Piece n) k h} (R : Rows L N (scale s))
    (I : Fin L.m → ℝ) (same : ∀ i ∈ R.sites, R.weight i = I i) :
    R.reward h = (∑ i ∈ R.sites, rate L s I i)*h + ∑ i ∈ R.sites, fixed L s i := by
  rw [Rows.reward,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by
    unfold Rows.row rate fixed Rows.toll
    rw [same i hi]
    ring

end Reservations.Spokes
