import Reservations.SoftTodayDirect

/-!
# Two exits per selected component at each height

The only unabsorbed terminals can be isolates. Thus after contraction
every selected component has two exits unless the rank already spans
the block. This is the direct forest estimate used below.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure Paths.Direct
set_option maxHeartbeats 4800000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}

def twoExitFee (t m p k : ℕ) : ℝ :=
  max (0.9898*((t:ℝ)-p-2*k)+0.2602*(m:ℝ)) (1.25*(m:ℝ)-1.986*((p:ℝ)+k-1))

theorem two_exit_fee {t m p k a b : ℕ} (ha : a ≤ m) (hm : m ≤ t)
    (hc : b ≤ 1 ∨ 2*b ≤ t-a+p) (hr : b ≤ k+p) :
    1.25*(a:ℝ) ≤ 0.832*(((k:ℤ)+p-b:ℤ):ℝ) + (second:ℝ)*(((k:ℤ)+p-b:ℤ):ℝ) +
      twoExitFee t m p k := by
  have h₁ := le_max_left (0.9898*((t:ℝ)-p-2*k)+0.2602*(m:ℝ))
    (1.25*(m:ℝ)-1.986*((p:ℝ)+k-1))
  have h₂ := le_max_right (0.9898*((t:ℝ)-p-2*k)+0.2602*(m:ℝ))
    (1.25*(m:ℝ)-1.986*((p:ℝ)+k-1))
  have hb : (b:ℝ) ≤ k+(p:ℝ) := by exact_mod_cast hr
  have ha' : (a:ℝ) ≤ m := by exact_mod_cast ha
  have hsec : (second:ℝ) = 1.15400023 := by norm_num [second,Column.xiF]
  unfold twoExitFee
  rw [hsec]
  push_cast
  rcases hc with h|h
  · have hb' : (b:ℝ) ≤ 1 := by exact_mod_cast h
    linarith only [hb',ha',hb,h₂]
  have he : 2*(b:ℝ) + a ≤ (t:ℝ)+p := by exact_mod_cast (by omega : 2*b+a ≤ t+p)
  linarith only [he,h₁,hb,ha']

theorem Orientation.double_layer (o : q.Orientation H J)
    (hj : q.relevant J) (hh : Forest H (q.heavyPool J)) (w : ℝ) :
    1.25*count (q.marked J) (q.height J) w ≤ 0.832*rank H (o.edges w) +
      (second:ℝ)*rank H (o.edges w) + twoExitFee (q.terminals J).card (q.marked J).card
        (q.isolates J).card (q.heavyClasses H J).card := by
  have small := q.counted_sub J w
  have ne : (J \ q.uncounted J w).Nonempty := by
    obtain ⟨i,hi⟩ := hj.2.1
    exact ⟨i,mem_sdiff.mpr ⟨(mem_inter.mp hi).1,q.ordinary_out J w (mem_inter.mp hi).2⟩⟩
  let G := q.indexed (H ∪ o.edges w)
  have sub : q.indexed H ≤ G := q.indexed_mono subset_union_left
  have A := o.retained hh hj.1 w
  have B := o.retained_simple hh w
  have hc := (mem_filter.mp hj.1).2.core_biconnected
  have hU := q.uncounted_sub J w
  have hr := clusters_card_le sub J
  have limit : (clusters G J).card ≤ 1 ∨
      2*(clusters G J).card ≤ (q.terminals J).card - (q.counted J w).card + (q.isolates J).card := by
    have eq : (q.uncounted J w).card = (q.terminals J).card - (q.counted J w).card :=
      card_sdiff_of_subset small
    by_cases hu : 2 ≤ (q.uncounted J w).card
    · right
      have h₂ := two_exits hc A hU hu
      have h₁ := card_le_card (unabsorbed_subset (J:=J) (U:=q.uncounted J w) sub)
      rw [q.unabsorbed_eq hj.1 hh (show q.uncounted J w ⊆ q.terminals J from sdiff_subset)] at h₁
      have h₃ := card_le_card (show q.isolates J ∩ q.uncounted J w ⊆ q.isolates J from
        inter_subset_left)
      rw [selected_card hU B,← eq]
      dsimp only [G] at *
      omega
    left
    have := component_limit_base hc ne hU A B
    dsimp only [G] at *
    omega
  rw [q.component_count hj.1 hh] at hr
  rw [o.rB_eq hj.1 hh,rB,componentRank,q.component_count hj.1 hh,Nat.cast_add]
  exact two_exit_fee (card_le_card (show q.counted J w ⊆ q.marked J from filter_subset _ _))
    (card_le_card (q.mark_terminal_base J)) limit hr

theorem height_integral (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (ht : Covers T (q.blockEdges J) H q.cap) :
    q.allMarks J ≤ (∑ e ∈ T \ H, q.cap e) + q.directBudget J +
      (Column.ell:ℝ)*twoExitFee (q.terminals J).card (q.marked J).card
        (q.isolates J).card (q.heavyClasses H J).card := by
  obtain ⟨o⟩ := q.orientation H hx hq hj.1
  have paid := o.integrated hx hq hj.1 ht (empty_setting hh) (fun _ => 0)
    (fun _ h => (notMem_empty _ h).elim) (fun _ h => (notMem_empty _ h).elim)
    (twoExitFee (q.terminals J).card (q.marked J).card (q.isolates J).card
      (q.heavyClasses H J).card) (fun w _ _ => by
        rw [union_empty]
        exact o.double_layer hj hh w)
  rw [sum_empty,add_zero] at paid
  refine le_trans ?_ paid
  rw [allMarks,mul_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [markValue,height,ite_eq_left hp,mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  refine le_add_of_nonneg_right ?_
  split
  · exact mul_nonneg (by norm_num [Paths.Price.ν,Paths.Price.τ,Paths.Price.bp,Paths.Price.eps,
      Column.f,Column.zeta,Column.mu,Column.rho,Column.v]) (q.mark_delta hx hq hj.1 hp).le
  exact le_rfl

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.height_integral
