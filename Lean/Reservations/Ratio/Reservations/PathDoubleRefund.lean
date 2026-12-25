import Reservations.PathDoubleDeficit
import Reservations.PathDoubleExchange

/-!
# Section 6.7, half the total incidence in the covering comparison

The grouped ordinary ends are distinct. An exchange frees either
one of their incidence allowances, so the optimal locked basis saves
at least half their sum. The other interiors retain a whole allowance.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.RegionalDirections
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {T : Labels q.final.card}
  {B : q.BlockTrees} (A : RegionalDirections B T) (G : Edges n) {hj : J ∈ q.cyclic}
  (s : (A.blocks J hj).Single)

theorem single_spare (hx : x ∈ subtourLP n) (hq : q.Full) :
    q.hardLoss J - (A.blocks J hj).groupLoss + q.loss s.o + surcharge x s.v +
    (A.blocks J hj).unusedAt ≤ A.unused G J := by
  rw [unused,blockBill,dite_eq_left hj,s.slots,mul_one]
  exact s.spare G hx hq

include s in
theorem single_refund (hx : x ∈ subtourLP n) (hq : q.Full) :
    q.hardLoss J/2 ≤ A.unused G J + B.refund J := by
  let b := A.blocks J hj
  let re := A.unused G J + B.refund J - (q.hardLoss J - b.groupLoss)
  have hh := A.single_spare G s hx hq
  have h₀ : 0 ≤ re := by
    have hm : 0 ≤ b.unusedAt := sum_nonneg fun _ he => s.margin_nn hx hq he
    unfold re
    dsimp only [b] at hm ⊢
    linarith only [hh,hm,B.refund_nn (mem_filter.mp hj).1,surcharge_nn (x:=x) s.v,
      q.loss_nn hx (q.ordinary_final (mem_inter.mp s.ho).2)]
  have at_edge (e) (he : e ∈ b.groupEdges) : q.loss (b.dirs.owner e) ≤ re := by
    obtain ⟨_,_,hi,hn⟩ := s.opposite he
    have hr := BlockTrees.single_refund (B:=B) (mem_filter.mp hj).1
      (mem_filter.mp he).1 s.off hi hn
    have hm : b.marginAt e ≤ b.unusedAt :=
      single_le_sum (f := b.marginAt) (fun _ hf => s.margin_nn hx hq hf) he
    rw [OrientedBlock.marginAt] at hm
    have hs := surcharge_nn (x:=x) (b.dirs.peer e)
    unfold re
    dsimp only [b] at hs hm ⊢
    linarith only [hh,hr,hm,hs,s.omitted_deficit hx hq]
  have ht := sum_le_sum at_edge
  rw [sum_const,nsmul_eq_mul] at ht
  have hc := mul_le_mul_of_nonneg_right (show (b.groupEdges.card:ℝ) ≤ 2 from
    by exact_mod_cast s.capacity) h₀
  have hsum : b.groupLoss ≤ 2*re := ht.trans hc
  have hg : b.groupLoss ≤ q.hardLoss J := s.group_bound hx
  unfold re at hsum
  linarith only [hsum,hg]

end Reservations.Bands.Region.Schedule.RegionalDirections
#print axioms Reservations.Bands.Region.Schedule.RegionalDirections.single_refund
