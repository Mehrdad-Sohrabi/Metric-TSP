import Reservations.PathMarkComponents
import Reservations.PathRankLayer
import Reservations.PathNetComponents

/-!
# Direct forest prices at all heights

Compare the two-rank formula with an empty star forest. At each height
the component count of retained direct links is at most one if there
are at most two uncounted terminals, and otherwise is bounded by the
number uncounted minus one. This pays large marks at their own height.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure Paths.Direct
set_option maxHeartbeats 4900000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}

def directFee (t m p k : ℕ) : ℝ :=
  max (1.25*min (m:ℝ) ((t:ℝ)-p-k-1)) (1.25*(m:ℝ)-1.986*((p:ℝ)+k-1))

theorem count_fee {t m p k a b : ℕ} (ha : a ≤ m)
    (hc : b+1 ≤ max 2 (t-a)) (hr : b ≤ k+p) :
    1.25*(a:ℝ) ≤ 0.832*(((k:ℤ)+p-b:ℤ):ℝ) + (second:ℝ)*(((k:ℤ)+p-b:ℤ):ℝ) +
      directFee t m p k := by
  have h₁ := le_max_left (1.25*min (m:ℝ) ((t:ℝ)-p-k-1))
    (1.25*(m:ℝ)-1.986*((p:ℝ)+k-1))
  have h₂ := le_max_right (1.25*min (m:ℝ) ((t:ℝ)-p-k-1))
    (1.25*(m:ℝ)-1.986*((p:ℝ)+k-1))
  have hb : (b:ℝ) ≤ k+(p:ℝ) := by exact_mod_cast hr
  have hm : (a:ℝ) ≤ m := by exact_mod_cast ha
  have hsec : (second:ℝ) = 1.15400023 := by norm_num [second,Column.xiF]
  unfold directFee
  rw [hsec]
  push_cast
  by_cases h : b ≤ 1
  · have hb' : (b:ℝ) ≤ 1 := by exact_mod_cast h
    linarith only [hb',hm,hb,h₂]
  have ht' : (b:ℝ)+1+a ≤ (t:ℝ) := by exact_mod_cast (by omega : b+1+a ≤ t)
  have he := (le_min (show (a:ℝ) - (k+(p:ℝ)-b) ≤ m by linarith only [hb,hm])
    (show (a:ℝ) - (k+(p:ℝ)-b) ≤ t-(p:ℝ)-k-1 by linarith only [ht']))
  linarith only [he,h₁,hb]

theorem empty_setting (hh : Forest H (q.heavyPool J)) :
    Setting (q.blockEdges J) H ∅ (q.directEdges H J) := by
  have sub := hh.sub.trans (show q.heavyPool J ⊆ q.blockEdges J from inter_subset_right)
  refine ⟨(q.block_sub J).trans q.F_sub,by rw [union_empty]; exact union_subset sub (q.direct_sub _ _),
    by simp,?_,by simpa using hh.acyclic⟩
  rw [union_empty]
  apply Finset.disjoint_left.mpr
  intro e he hd
  induction e using Sym2.ind with
  | _ i j =>
    have hm := q.basis_touches hh (q.adj_of_mem (sub.trans (q.block_sub _)) he)
    obtain ⟨_,_,u,hu,v,_,hv,eq⟩ := mem_filter.mp hd
    have hn := (mem_sdiff.mp (mem_filter.mp hu).2.1).2
    change s(q.U i,q.U j) = s(u,v) at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hm.elim hn hv
    exact hm.elim hv hn

theorem Orientation.fee_layer (o : q.Orientation H J)
    (hj : q.relevant J) (hh : Forest H (q.heavyPool J)) (w : ℝ) :
    1.25*count (q.marked J) (q.height J) w ≤ 0.832*rank H (o.edges w) +
      (second:ℝ)*rank H (o.edges w) + directFee (q.terminals J).card (q.marked J).card
        (q.isolates J).card (q.heavyClasses H J).card := by
  have small := q.counted_sub J w
  have ne : (J \ q.uncounted J w).Nonempty := by
    obtain ⟨i,hi⟩ := hj.2.1
    exact ⟨i,mem_sdiff.mpr ⟨(mem_inter.mp hi).1,q.ordinary_out J w (mem_inter.mp hi).2⟩⟩
  have hc := component_limit_base (mem_filter.mp hj.1).2.core_biconnected ne
    (q.uncounted_sub _ _) (o.retained hh hj.1 w) (o.retained_simple hh w)
  rw [uncounted,card_sdiff_of_subset small] at hc
  have hr := clusters_card_le (q.indexed_mono (show H ⊆ H ∪ o.edges w from subset_union_left)) J
  rw [q.component_count hj.1 hh] at hr
  rw [o.rB_eq hj.1 hh,rB,componentRank,q.component_count hj.1 hh,Nat.cast_add]
  exact count_fee
    (card_le_card (show q.counted J w ⊆ q.marked J from filter_subset _ _)) hc hr

theorem direct_integral (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (ht : Covers T (q.blockEdges J) H q.cap) :
    q.allMarks J ≤ (∑ e ∈ T \ H, q.cap e) + q.directBudget J +
      (Column.ell:ℝ)*directFee (q.terminals J).card (q.marked J).card
        (q.isolates J).card (q.heavyClasses H J).card := by
  obtain ⟨o⟩ := q.orientation H hx hq hj.1
  have paid := o.integrated hx hq hj.1 ht (empty_setting hh) (fun _ => 0)
    (fun _ h => (notMem_empty _ h).elim) (fun _ h => (notMem_empty _ h).elim)
    (directFee (q.terminals J).card (q.marked J).card (q.isolates J).card
      (q.heavyClasses H J).card) (fun w _ _ => by
        rw [union_empty]
        exact o.fee_layer hj hh w)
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
#print axioms Reservations.Bands.Region.Schedule.direct_integral
