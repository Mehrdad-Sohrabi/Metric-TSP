import Reservations.PathTodayTwinBill

/-!
# §6.7. The flat tariff on a single string

An arbitrary saturated strategy may pay the full main-contact tariff
on either failed end. Interpolating the actual face against the cap
before adding this tariff preserves the entire bridge allowance.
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

theorem tip_flat {v m r : ℝ} (hm : 0 ≤ m)
    (hf : v ≤ (Column.f:ℝ)) (hs : v ≤ m+r) :
    v+Paths.Global.T*(Column.f:ℝ) ≤ ((Column.R:ℝ)-1) + m/2 +
      min (Paths.Price.eps:ℝ) (((Paths.Price.eps:ℝ)/Column.f)*r) := by
  have hp : (Column.f:ℝ)+Paths.Global.T*(Column.f:ℝ) = (Column.R:ℝ)-1+Paths.Price.eps ∧
      0 ≤ (Paths.Price.eps:ℝ)/Column.f ∧ (Paths.Price.eps:ℝ)/Column.f ≤ 1/2 ∧
      (Paths.Price.eps:ℝ)/Column.f ≤ 1 ∧
      (Paths.Price.eps:ℝ)/Column.f * Column.f = Paths.Price.eps := by
    norm_num [Paths.Global.T,Paths.Price.T,Paths.Price.eps,Column.R,Column.B,Column.f,
      Column.v,Column.zeta,Column.mu,Column.rho]
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := hp
  rw [← sub_le_iff_le_add']
  refine le_min ?_ ?_
  · linarith only [h₀,hm,hf]
  linarith only [h₀,h₄,mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr h₃),
    mul_le_mul_of_nonneg_left hs h₁,mul_le_mul_of_nonneg_right h₂ hm]

namespace TwinEnd
variable {B : q.BlockTrees} {K : Finset (Piece n)}
  (a : q.TwinEnd H T J U X) (s : q.TwinSegment J U X Z I)
  (b : q.TwinEnd H T J V Y) (t : q.TwinSegment J V Y W K)
include a s

theorem flat_allocate (hx : x ∈ subtourLP n) (hq : q.Full) (hc : B.completionCap J < 1) :
    face x U X-surcharge x X-q.loss U+Paths.Global.T*(Column.f:ℝ) ≤
      ((Column.R:ℝ)-1) + ((∑ V ∈ I, q.loss V)+B.completionCap J)/2 +
        q.tipDebit (insert U I) Z := by
  refine tip_flat ?_ ?_ ?_
  · exact add_nonneg (sum_nonneg fun _ h =>
      q.loss_nn hx (q.ordinary_final (mem_inter.mp (s.inside h)).2))
      (sum_nonneg fun _ _ => q.cap_nn hx _)
  · linarith only [q.raw_deficit hx hq a.b.g.rel.1 a.owner a.usable_link]
  linarith only [a.face_bound s hx hc,surcharge_nn (x:=x) X]

include b t
theorem flat_allocated (hx : x ∈ subtourLP n) (hq : q.Full) (hc : B.completionCap J < 1)
    (hne : U ≠ V) (hxy : X ≠ Y) :
    (face x U X-surcharge x X)+(face x V Y-surcharge x Y)+
      Paths.Global.T*((Column.f:ℝ)*2) ≤
      2*((Column.R:ℝ)-1) + B.completionCap J + q.hardLoss J + q.bridgeCreditAt J := by
  linarith only [a.flat_allocate s hx hq hc,b.flat_allocate t hx hq hc,
    a.debit_sum s b t hx hne hxy,a.open_losses s b hx hne,b.open_losses t a hx hne.symm]

end TwinEnd
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwinEnd.flat_allocated
