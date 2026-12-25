import Reservations.PathTodayPolesBypass
import Reservations.PathShoreBudget

/-!
# §6.7. Ordinary vertices on parallel strings beside several isolates

These are the confinement and terminal tests used in the two-pole proof.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W X Y Z S : Piece n}
  {H T F : Labels q.final.card}

namespace TwoPoles
theorem exposure (g : q.TwoPoles J)
    (hm : 2 ≤ (q.strings J).card) (ha : A ∈ q.strings J) (hu : U ∈ A) :
    q.exposureAt A U = q.loss U + ∑ V ∈ q.terminals J, q.bond q.F U V := by
  have hj := g.rel
  have hb := q.blocks.sub _ (mem_filter.mp hj.1).1
  have hs := (component_sub ha).trans (show J ∩ q.ordinary ⊆ J from inter_subset_left)
  have hd : Disjoint A (q.terminals J) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h').2 (mem_inter.mp (component_sub ha h)).2
  have he : (∑ V ∈ A ∪ q.terminals J, q.bond q.F U V) = q.reception q.F U := by
    refine sum_subset (union_subset (hs.trans hb) (sdiff_subset.trans hb)) fun V hv hn => ?_
    exact ite_eq_right fun h => hn ((union_subset (subset_union_left (s₂:=q.terminals J))
      (sdiff_subset.trans subset_union_right)) (g.confined hm ha hu
      (mem_filter.mpr ⟨hv,q.indexed_le Subset.rfl h⟩)))
  rw [sum_union hd,(q.reception_full U).resolve_right (not_not.mpr (hb (hs hu)))] at he
  unfold exposureAt
  linarith only [he]

theorem cut (hx : x ∈ subtourLP n)
    (g : q.TwoPoles J)
    (hm : 2 ≤ (q.strings J).card) (ha : A ∈ q.strings J) :
    2 ≤ (∑ U ∈ A, q.loss U) + ∑ V ∈ q.terminals J, ∑ U ∈ A, q.bond q.F V U := by
  have hj := g.rel
  have hb := q.blocks.sub _ (mem_filter.mp hj.1).1
  have hs := (component_sub ha).trans (show J ∩ q.ordinary ⊆ J from inter_subset_left)
  obtain ⟨V,hv⟩ := q.terminal_present hj
  have h := q.exposure_two hx (hs.trans hb) (component_nonempty ha) (fun hn =>
    (mem_sdiff.mp hv).2 (mem_inter.mp (component_sub ha (hn (hb (mem_sdiff.mp hv).1)))).2)
  rw [edgeExposure,sum_congr rfl (fun _ hu => g.exposure hm ha hu),
    sum_add_distrib,sum_comm (s := A) (t := q.terminals J)] at h
  exact h.trans_eq (congrArg (_ + ·)
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => q.bond_rev q.F _ _))

end TwoPoles
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.TwoPoles.cut
