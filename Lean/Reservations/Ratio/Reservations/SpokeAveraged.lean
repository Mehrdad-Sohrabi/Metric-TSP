import Reservations.SpokeS5

/-!
# Averaging (S5) across a common cutoff for several different level units

Each level has its own contact-loss budget, price scale and selected
sites. The finite logarithmic average selects one common cutoff and a
single multilevel experiment. It never adds gains of different tours.
-/
noncomputable section
namespace Reservations.Spokes
open TSPGap Finset Classical PriceIntervals RecursiveTSP RecursiveTSP.Price Bands Bands.Schedules
set_option maxHeartbeats 2000000
variable {events : Finset ℝ} (P : Partition events)

theorem choose_layers (J : Finset ℤ) (s v b : ℤ → ℝ) (D : ℤ → Cell → ℝ)
    (G : Cell → ℝ) (hs : ∀ j ∈ J, 0 ≤ s j) (hv : ∀ j ∈ J, 0 ≤ v j)
    (hd : ∀ j ∈ J, ∀ a ∈ P.cells, 0 ≤ D j a)
    (cover : ∀ j ∈ J, (∑ a ∈ P.cells, width a * D j a)/2 ≤ b j) (A Z C : ℝ)
    (claims : ∀ a ∈ P.cells, A*cutoff a + Z ≤
      2.70*G a + C + ∑ j ∈ J, penalty (s j) (v j) (D j) a) :
    ∃ a ∈ P.cells, A*meanHeight + Z ≤
      2.70*G a + C + ∑ j ∈ J, budget (s j) (v j) (b j) := by
  have hn : P.cells.Nonempty := by
    by_contra! h
    have eq := P.mean (by norm_num)
    rw [h,sum_empty] at eq
    norm_num at eq
  obtain ⟨a,ha,hmax⟩ := exists_max_image _ G hn
  refine ⟨a,ha,le_of_mul_le_mul_left ?_ pos⟩
  have bound := sum_le_sum (s := J) fun j hj =>
    cost_bound P (s j) (v j) (b j) (D j) (hs j hj) (hv j hj) (hd j hj) (cover j hj)
  rw [sum_comm, ← mul_sum] at bound
  have point (t) (ht : t ∈ P.cells) :
      mass t*(A*cutoff t+Z) ≤ mass t*(2.70*G a+C) +
        ∑ j ∈ J, mass t*penalty (s j) (v j) (D j) t := by
    rw [← mul_sum,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (P.positive (by norm_num) ht).le
    linarith only [claims t ht,hmax _ ht]
  have eq := sum_le_sum point
  have total : (∑ x ∈ P.cells, mass x) = length := P.exact
  rw [mean_affine P,sum_add_distrib,← sum_mul,total] at eq
  linarith only [eq,bound]

end Reservations.Spokes

namespace Reservations.Bands.Schedules.ContactFamily.Networks
open TSPGap Finset Classical PriceIntervals RecursiveTSP RecursiveTSP.Price Spokes
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : Schedules d hx} {T : Labels n} {F : ContactFamily L T}
    (B : Networks F) (W : Realized L T)

theorem single_row (hc : IsMetric c) (hT : Greedy L.priorityKey T)
    {events : Finset ℝ} (P : Partition events) {a : PriceIntervals.Cell} (ha : a ∈ P.cells)
    (j : ↥F.levels) (v : ℝ) (D : PriceIntervals.Cell → ℝ) (sites : Finset (Fin L.m)) (I : Fin L.m → ℝ)
    (time : F.h j = cutoff a) (same : (B.rows j).sites = sites)
    (weight : ∀ i ∈ (B.rows j).sites, (B.rows j).weight i = I i)
    (loss : (B.net j).lost ≤ 1.10*D a + 0.55*v) :
    (∑ i ∈ sites, Spokes.rate L (d.s j) I i)*cutoff a + (∑ i ∈ sites, fixed L (d.s j) i) ≤
      2.70*(Windows.floorPrice d j*(B.net j).contribution (B.rows j).sites.card (B.rows j).charges) +
      (∑ i ∈ sites, Grid.spendable W i) + penalty (d.s j) v D a := by
  have h := cell_bound P ha
  have t := (B.rows j).funded W hc hT (time.symm ▸ h.1) (time.symm ▸ h.2)
  have af : (B.rows j).reward (F.h j) =
      (∑ i ∈ (B.rows j).sites, Spokes.rate L (d.s j) I i)*F.h j +
        ∑ i ∈ (B.rows j).sites, fixed L (d.s j) i :=
    row_affine (s := d.s j) (B.rows j) I weight
  rw [af, Rows.funds, same] at t
  have nn : 0 ≤ 2.70*Windows.floorPrice d j*F.h j/0.734 := by
    have h₁ := Windows.floor_pos d j
    have h₂ := (F.widths j j.property).1
    positivity
  rw [same,← time,penalty,← time]
  change _ ≤ _ + 2.70*Windows.floorPrice d j*F.h j/0.734*(1.10*D a+0.55*v)
  linear_combination t + mul_le_mul_of_nonneg_left loss nn

theorem all_rows (hc : IsMetric c) (hT : Greedy L.priorityKey T)
    {events : Finset ℝ} (P : Partition events) {a : PriceIntervals.Cell} (ha : a ∈ P.cells)
    (J : Finset ℤ) (v : ℤ → ℝ) (D : ℤ → PriceIntervals.Cell → ℝ)
    (sites : ℤ → Finset (Fin L.m)) (I : ℤ → Fin L.m → ℝ)
    (levels : F.levels = J) (time : ∀ j ∈ F.levels, F.h j = cutoff a)
    (same : ∀ j, (B.rows j).sites = sites j)
    (weight : ∀ j, ∀ i ∈ (B.rows j).sites, (B.rows j).weight i = I j i)
    (loss : ∀ j : ↥F.levels, (B.net j).lost ≤ 1.10*D j a + 0.55*v j) :
    (∑ j ∈ J, ∑ i ∈ sites j, Spokes.rate L (d.s j) (I j) i)*cutoff a +
      (∑ j ∈ J, ∑ i ∈ sites j, fixed L (d.s j) i) ≤
      2.70*B.total + (∑ j ∈ J, ∑ i ∈ sites j, Grid.spendable W i) +
        ∑ j ∈ J, penalty (d.s j) (v j) (D j) a := by
  have row (j : ↥F.levels) := B.single_row W hc hT P ha j (v j) (D j) (sites j) (I j)
    (time _ j.property) (same j) (weight j) (loss j)
  have r := sum_le_sum (s := univ) fun j _ => row j
  simp only [sum_add_distrib,← sum_mul,← mul_sum] at r
  rw [← levels,← sum_coe_sort F.levels (fun j => ∑ i ∈ sites j, Spokes.rate L (d.s j) (I j) i),
    ← sum_coe_sort F.levels (fun j => ∑ i ∈ sites j, fixed L (d.s j) i),
    ← sum_coe_sort F.levels (fun j => ∑ i ∈ sites j, Grid.spendable W i),
    ← sum_coe_sort F.levels (fun j => penalty (d.s j) (v j) (D j) a)]
  exact r

end Reservations.Bands.Schedules.ContactFamily.Networks
