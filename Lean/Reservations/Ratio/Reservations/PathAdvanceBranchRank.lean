import Reservations.PathAdvanceHeight
import Reservations.PathAdvanceTurnMarks

/-!
# A direct forest paying a fixed .205 per displaced attachment

At levels with at least two uncounted terminals, the number of
counted marks is at most the uncontracted direct rank plus the
number of spare terminals and the number of extra heavy classes.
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
open Paths.Direct
variable {S : Labels q.final.card}

theorem Orientation.reserve_edge (o : q.Orientation H J)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (he : e ∈ q.directEdges H J) :
    Paths.Graphic.charge 1.25 0 0.205 (o.price e) ≤ q.cap e + o.bonus e := by
  have h := o.paid hx hq hj he
  rw [Paths.Graphic.charge_eq] at h ⊢
  have a := (le_max_left _ _).trans h
  have b := (le_max_right _ _).trans h
  have hh := (q.height_range hx hq hj (o.fromMark e)).1
  change 0 ≤ o.price e at hh
  unfold Schedule.cap
  have step := mul_le_mul_of_nonneg_right turnMark_limits.2.2.2.2 hh
  apply max_le <;> linarith only [a,b,step,turnMark_limits.2.2.2.1]

theorem Orientation.reserve_layer (o : q.Orientation H J)
    (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card) (w : ℝ) :
    count (q.marked J) (q.height J) w ≤ rank H (o.edges w) +
      ((q.spare H J:ℝ) + (q.heavyClasses H J).card - 1) := by
  have small := q.counted_sub J w
  have ne : (J \ q.uncounted J w).Nonempty := by
    obtain ⟨i,hi⟩ := hj.2.1
    exact ⟨i,mem_sdiff.mpr ⟨(mem_inter.mp hi).1,q.ordinary_out J w (mem_inter.mp hi).2⟩⟩
  have one := component_limit_base (mem_filter.mp hj.1).2.core_biconnected ne
    (q.uncounted_sub J w) (o.retained hh hj.1 w) (o.retained_simple hh w)
  have eq : (q.uncounted J w).card = (q.terminals J).card - (q.counted J w).card :=
    card_sdiff_of_subset small
  have k := card_le_card (show q.counted J w ⊆ q.marked J from filter_subset _ _)
  rw [max_eq_right (by omega : 2 ≤ (q.uncounted J w).card)] at one
  have d : ((clusters (q.indexed (H ∪ o.edges w)) J).card:ℝ) + 1 +
      ((q.counted J w).card:ℝ) ≤ ((q.terminals J).card:ℝ) := by
    exact_mod_cast (show (clusters (q.indexed (H ∪ o.edges w)) J).card + 1 +
      (q.counted J w).card ≤ (q.terminals J).card by omega)
  rw [o.rB_eq hj.1 hh,rB,componentRank,q.component_count hj.1 hh,spare]
  change ((q.counted J w).card:ℝ) ≤ _
  push_cast
  linarith only [d]

theorem reserve_integral (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J))
    (ht : Covers T (q.blockEdges J) H q.cap)
    (hm : (q.marked J).card + 2 ≤ (q.terminals J).card)
    (g : Setting (q.blockEdges J) H S (q.directEdges H J))
    (d : Vec q.final.card) (hs : ∀ e ∈ S, d e ≤ q.cap e) (hc : ∀ e ∈ S, d e ≤ 0.205) :
    1.25*(∑ U ∈ q.marked J, q.height J U) + (∑ e ∈ S, d e) ≤
      (∑ e ∈ T \ H, q.cap e) + q.directBudget J +
        0.365*((q.spare H J:ℝ)+(q.heavyClasses H J).card - 1) := by
  obtain ⟨o⟩ := q.orientation H hx hq hj.1
  let k : ℝ := (q.spare H J:ℝ)+(q.heavyClasses H J).card - 1
  have hk : 0 ≤ k := by
    have u : (1:ℝ) ≤ ((q.heavyClasses H J).card:ℝ) :=
      by exact_mod_cast q.classes_positive hj.2.1 H
    have a : (0:ℝ) ≤ (q.spare H J:ℝ) :=
      by exact_mod_cast q.spare_nn hj.1 hh (q.relevant_two hj)
    unfold k
    linarith only [u,a]
  have hi := ht.direct (α:=1.25) (β:=0) (k:=1.25) (fee:=1.25*k)
    g o.price (q.marked J) (q.height J)
    (show 0 ≤ (Column.ell:ℝ) by norm_num [Column.ell])
    (fun i _ => q.height_range hx hq hj.1 i)
    (fun e _ => q.height_range hx hq hj.1 (o.fromMark e))
    (by norm_num) (fun e _ => q.cap_nn hx e)
    (fun _ he => o.bonus_nn hx hq hj.1 he) hs hc
    (fun _ he => o.reserve_edge hx hq hj.1 he)
    (fun w _ _ => by
      rw [zero_mul,add_zero,← mul_add]
      exact mul_le_mul_of_nonneg_left (o.reserve_layer hj hh hm w) (by norm_num))
  have lim : (Column.ell:ℝ)*1.25 ≤ 0.365 := by norm_num [Column.ell]
  exact hi.trans (add_le_add (add_le_add le_rfl (o.total hx hq hj.1))
    ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right lim hk)))

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.reserve_integral
