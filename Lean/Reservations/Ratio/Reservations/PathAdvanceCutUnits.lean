import Reservations.PathAdvanceCutDense
import Reservations.PathAdvanceCutSparse

/-!
# The remaining block cost after counting low-degree cuts

In units of 1/4000 charge 1266 per extra component and 1672 per
heavy cycle. Only blocks with at least two unmarked terminals may
also charge 213 per low-degree cut. From this combined cost subtract
869 per spare terminal and one per isolate in the sparse case.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

def cutUnits (q : Schedule R R.children) (H : Labels q.final.card)
    (J : Finset (Piece n)) : ℕ :=
  let k := (q.heavyClasses H J).card
  let b := 1266*(k-1) + 1672*q.cycles J
  if (q.marked J).card + 2 ≤ (q.terminals J).card then
    b + 213*(q.lowCuts J).card -
      (869*((q.terminals J).card-(q.isolates J).card-2*k) + (q.isolates J).card)
  else b

theorem cutUnits_one (hk : (q.heavyClasses H J).card = 1) (hz : q.cycles J = 0)
    (h : 0 < q.cutUnits H J) :
    (q.marked J).card + 2 ≤ (q.terminals J).card ∧
      4*((q.terminals J).card-(q.isolates J).card-2) < (q.lowCuts J).card := by
  simp only [cutUnits,hk,hz] at h
  split at h <;> omega

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)


theorem cutUnits_limit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (hp : 2 ≤ (q.isolates J).card)
    (ne : (q.terminals J).card ≠ (q.isolates J).card + 2) :
    P.localGap A G J ≤ (q.cutUnits (B.heavy J) J:ℝ) / 4000 := by
  have hb := (mem_filter.mp hj.1).1
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have ht : (q.isolates J).card + 2*(q.heavyClasses (B.heavy J) J).card ≤
      (q.terminals J).card := by
    have := q.classes_bound hj.1 (B.basis J hb) (q.relevant_two hj)
    omega
  simp only [cutUnits]
  split
  next sparse =>
    have lim := P.sparse_cut_limit A G hx hq hs hsat hj sparse
    have diff (i j : ℕ) : (i:ℝ)-j ≤ ((i-j:ℕ):ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show i ≤ (i-j)+j by omega)
    refine le_trans ?_ (div_le_div_of_nonneg_right (diff _ _) (by norm_num))
    unfold spare at lim
    push_cast at lim
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hk,Nat.cast_sub (by omega :
      2*(q.heavyClasses (B.heavy J) J).card ≤ (q.terminals J).card-(q.isolates J).card),
      Nat.cast_sub (by omega : (q.isolates J).card ≤ (q.terminals J).card)]
    push_cast
    linarith only [lim]
  next dense =>
    have lim := P.dense_cut_limit A G hx hq hs hsat hj hp ne (by omega)
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hk]
    push_cast
    linarith only [lim]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.cutUnits_limit

