import Reservations.PathAdvanceEndRanks

/-! # The first rank cannot lose every selected component

Every selected component has at least two exits. Since an ordinary
vertex exists, at least one such component occurs before contraction. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}
namespace Orientation
variable (o : q.Orientation H J)

theorem first_extra (demand : q.Assignments J S) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) {w : ℝ} (hu : 2 ≤ (q.uncounted J w).card) :
    ((q.countedIsolates J w).card:ℤ) + (q.heavyClasses H J).card + 1 ≤
      o.rB w + (q.uncountedHeavy J w).card := by
  have layer := demand.layer hj.1 hh o w
  have e := (layer.images hu).2.1
  have first := layer.first
  rw [q.selected_count hj.1 hh w,q.split_ordinary hj.1 hh w] at first
  obtain ⟨U,hu'⟩ := hj.2.1
  obtain ⟨uj,uo⟩ := mem_inter.mp hu'
  have live : (J \ q.uncounted J w).Nonempty := ⟨U,mem_sdiff.mpr ⟨uj,fun h =>
    (mem_sdiff.mp (mem_sdiff.mp h).1).2 uo⟩⟩
  have pos : 0 < (Residual.selected (q.indexed (H ∪ o.edges w)) J (q.uncounted J w)).card := by
    rw [Residual.selected_image]
    exact card_pos.mpr (live.image _)
  unfold rB
  omega

theorem pair_layer (demand : q.Assignments J S) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (many : 2 ≤ (q.isolates J \ q.marked J).card)
    (ha : q.spare H J = 0) (hk : (q.heavyClasses H J).card = 2) (w : ℝ) :
    1.212*count (q.marked J) (q.height J) w ≤
      0.856*rank H (o.edges w)+1.138*rank (H ∪ S) (o.edges w)+0.786 +
      (-0.426)*count (q.isolates J ∩ q.marked J) (q.height J) w := by
  have hu : 2 ≤ (q.uncounted J w).card := by
    refine many.trans (card_le_card fun W hw => ?_)
    obtain ⟨wi,wm⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨(mem_filter.mp wi).1,fun h => wm (mem_filter.mp h).1⟩
  have r := o.R1 demand hj.1 hh hu (o.imageOK hj.1 hh demand w)
  have first := o.first_extra demand hj hh hu
  dsimp only [surplus] at r
  have extra : 1 ≤ (q.countedIsolates J w).card + (q.uncountedHeavy J w).card ∨
      1 ≤ o.surplus S w := by
    unfold surplus
    omega
  have price : 1212*((q.countedIsolates J w).card + (4:ℤ) - (q.uncountedHeavy J w).card) ≤
      856*o.rB w + 1138*o.rS S w + 786 - 426*(q.countedIsolates J w).card := by
    unfold surplus at extra
    rcases extra with h|h <;> omega
  have iso : count (q.isolates J ∩ q.marked J) (q.height J) w =
      ((q.countedIsolates J w).card:ℝ) := by
    have eq : ((q.isolates J ∩ q.marked J).filter fun W => w ≤ q.height J W) =
        q.countedIsolates J w := by
      ext W
      simp only [mem_filter,mem_inter,countedIsolates,counted,and_assoc]
    rw [Paths.Graphic.count,eq]
  have h := (Int.cast_le (R:=ℝ)).mpr price
  rw [o.rB_eq hj.1 hh w,o.rS_eq demand hj.1 hh w,iso,q.counted_total hj.1 hh w,ha,hk]
  push_cast at h ⊢
  linarith only [h]

end Orientation
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Orientation.pair_layer
