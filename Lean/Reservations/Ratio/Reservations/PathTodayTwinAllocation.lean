import Reservations.PathTodayTwinTips

/-!
# §6.7. Mixing the raw and signed deficits for two end links

Each segment can be charged one half of its open-interval losses and
one half of the covering completion. Each interval avoids both owners.
The incidence allowance therefore suffices even when the two intervals
overlap. The far-end payments use the joint cut.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

theorem tip_mix {v m r : ℝ} (hm : 0 ≤ m)
    (hf : v ≤ (Column.f:ℝ)) (hs : v ≤ m+r) :
    (1+Paths.Global.T)*v ≤ ((Column.R:ℝ)-1) + m/2 +
      min (Paths.Price.eps:ℝ) (((Paths.Price.eps:ℝ)/Column.f)*r) := by
  have hp : (1+Paths.Global.T)*(Column.f:ℝ) = (Column.R:ℝ)-1+Paths.Price.eps ∧
      0 ≤ (Paths.Price.eps:ℝ)/Column.f ∧ (Paths.Price.eps:ℝ)/Column.f ≤ 1/2 ∧
      (Paths.Price.eps:ℝ)/Column.f ≤ 1 + Paths.Global.T ∧
      (Paths.Price.eps:ℝ)/Column.f * Column.f = Paths.Price.eps := by
    norm_num [Paths.Global.T,Paths.Price.T,Paths.Price.eps,Column.R,Column.B,Column.f,
      Column.v,Column.zeta,Column.mu,Column.rho]
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hp
  rw [← sub_le_iff_le_add']
  refine le_min ?_ ?_
  · linarith only [h₀,hm,mul_le_mul_of_nonneg_left hf tariff_values.2.1]
  linarith only [h₀,h₄,mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr h₃),
    mul_le_mul_of_nonneg_left hs h₁,mul_le_mul_of_nonneg_right h₂ hm]

namespace TwinEnd
variable {B : q.BlockTrees} {K : Finset (Piece n)}
  (a : q.TwinEnd H T J U X) (s : q.TwinSegment J U X Z I)
  (b : q.TwinEnd H T J V Y) (t : q.TwinSegment J V Y W K)
include a s

theorem allocate (hx : x ∈ subtourLP n) (hq : q.Full) (hc : B.completionCap J < 1) :
    (1+Paths.Global.T)*(face x U X-surcharge x X-q.loss U) ≤
      ((Column.R:ℝ)-1) + ((∑ V ∈ I, q.loss V)+B.completionCap J)/2 +
        q.tipDebit (insert U I) Z := by
  refine tip_mix ?_ ?_ ?_
  · exact add_nonneg (sum_nonneg fun _ h =>
      q.loss_nn hx (q.ordinary_final (mem_inter.mp (s.inside h)).2))
      (sum_nonneg fun _ _ => q.cap_nn hx _)
  · linarith only [q.raw_deficit hx hq a.b.g.rel.1 a.owner a.usable_link]
  linarith only [a.face_bound s hx hc,surcharge_nn (x:=x) X]

include b
theorem open_losses (hx : x ∈ subtourLP n) (hne : U ≠ V) :
    q.loss U + q.loss V + (∑ C ∈ I, q.loss C) ≤ q.hardLoss J := by
  have hu : U ∉ insert V I := fun h => (mem_insert.mp h).elim hne s.left
  rw [q.hard_eq a.b.g.rel,blockLosses,add_assoc,← sum_insert (b.not_inside a s),← sum_insert hu]
  exact sum_le_sum_of_subset_of_nonneg (insert_subset a.owner (insert_subset b.owner s.inside))
    (fun _ h _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp h).2))

include t
theorem allocated (hx : x ∈ subtourLP n) (hq : q.Full) (hc : B.completionCap J < 1)
    (hne : U ≠ V) (hxy : X ≠ Y) :
    (1+Paths.Global.T)*((face x U X-surcharge x X)+(face x V Y-surcharge x Y)) ≤
      2*((Column.R:ℝ)-1) + B.completionCap J + (1+Paths.Global.T)*q.hardLoss J +
        q.bridgeCreditAt J := by
  have ht : 0 ≤ Paths.Global.T := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.rho,Column.v,Column.zeta,Column.mu]
  have h₁ := a.open_losses s b hx hne
  have h₂ := b.open_losses t a hx hne.symm
  have hy : q.loss U + q.loss V ≤ q.hardLoss J := by
    exact (le_add_of_nonneg_right (sum_nonneg fun _ h =>
      q.loss_nn hx (q.ordinary_final (mem_inter.mp (s.inside h)).2))).trans h₁
  linarith only [a.allocate s hx hq hc,b.allocate t hx hq hc,
    a.debit_sum s b t hx hne hxy,h₁,h₂,mul_le_mul_of_nonneg_left hy ht]

end TwinEnd
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwinEnd.allocated
