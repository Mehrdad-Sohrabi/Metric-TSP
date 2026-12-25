import Reservations.PathNetGroups

/-!
# Credit for actual direct-edge completions in active blocks

At height zero all marks are counted. Extend the heavy forest by available
direct edges, compare its capped weight with the best completion, and use
the component bound for retained neighbors. The price 0.428 follows from
the direct incidence estimates for the selected schedule.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {H T : Labels q.final.card}

theorem direct_component_price (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Covers T (q.blockEdges J) H q.cap) (o : q.Orientation H J) :
    0.428 * (((T \ H).card:ℝ) + 1 - (clusters (q.indexed (H ∪ o.edges 0)) J).card) ≤
    ∑ e ∈ T \ H, q.cap e := by
  let A := H ∪ o.edges 0
  have hf := (q.block_sub J).trans q.F_sub
  have ha : A ⊆ q.blockEdges J := union_subset (hh.sub.trans inter_subset_right) (o.edge_sub 0)
  obtain ⟨S,hS,hs⟩ := Paths.Graphic.extend (ha.trans hf) (subset_union_left (s₂ := o.edges 0))
    hh.acyclic
  obtain ⟨V,hV,hv⟩ := Paths.Graphic.extend hf (hS.sub.trans ha) hS.acyclic
  have hm (e) (he : e ∈ S \ H) : 0.428 ≤ q.cap e := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    have hu : e ∈ o.edges 0 := (mem_union.mp (hS.sub he)).resolve_left hn
    exact q.direct_cap hx hq hj (mem_filter.mp hu).1
  have hu : 0.428*((S \ H).card:ℝ) ≤ ∑ e ∈ T \ H, q.cap e := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum hm).trans ((sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff hv Subset.rfl)
      (fun _ _ _ => q.cap_nn hx _)).trans (ht.best _ hV (hs.trans hv)))
  have h₁ := hS.count (ha.trans hf)
  have h₂ := ht.count hf
  have h₃ : ((S \ H).card:ℝ) + H.card = S.card := by exact_mod_cast card_sdiff_add_card_eq_card hs
  have h₄ : ((T \ H).card:ℝ) + H.card = T.card := by exact_mod_cast card_sdiff_add_card_eq_card ht.keeps
  have hb := (mem_filter.mp hj).1
  have hJ := q.blocks.sub _ hb
  rw [q.local_numComp hJ ha,Nat.cast_add] at h₁
  rw [q.local_numComp hJ Subset.rfl,q.one_block hb,Nat.cast_add,Nat.cast_one] at h₂
  unfold A at h₁
  linarith only [hu,h₁,h₂,h₃,h₄]


variable {q} {B : q.BlockTrees} {S : q.PriceSeed}

/-- Maximum number of missing marks in the last two terminal positions
that still has to be paid for after counting direct completions. -/
def endPenalty (q : Schedule R R.children) (J) :=
  max (0:ℝ) (2 + ((q.marked J).card:ℝ) - (q.terminals J).card)

/-- A lower bound on the number of capped direct edges in an extension. -/
def directCount (B : q.BlockTrees) (J) :=
  max (0:ℝ) (((q.marked J).card:ℝ) - (q.spare (B.heavy J) J:ℝ) -
    (((q.heavyClasses (B.heavy J) J).card:ℝ)-1) - q.endPenalty J)

theorem captured_direct (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    0.428*directCount B J ≤ B.completionCap J := by
  have hb := (mem_filter.mp hj.1).1
  have hh := B.basis J hb
  have he := B.best J hb
  have hp := q.spare_nn hj.1 hh (q.relevant_two hj)
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have hc : 0 ≤ B.completionCap J := sum_nonneg fun e _ => q.cap_nn hx e
  rw [directCount,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 0.428),mul_zero]
  refine max_le hc ?_
  rcases (q.marked J).eq_empty_or_nonempty with empty|hm
  · rw [empty,card_empty,Nat.cast_zero]
    have ha : 0 ≤ (q.spare (B.heavy J) J:ℝ) := by exact_mod_cast hp
    have hh' : (1:ℝ) ≤ (q.heavyClasses (B.heavy J) J).card := by exact_mod_cast hk
    have he' : 0 ≤ q.endPenalty J := le_max_left _ _
    linarith only [hc,ha,hh',he']
  obtain ⟨o⟩ := q.orientation (B.heavy J) hx hq hj.1
  have hg := q.mark_component_cap hx hq hj.1 hh o hm
  have hr := q.direct_component_price hx hq hj.1 hh he o
  have ht := q.completion_count hj.1 hh he.toForest he.keeps
  have hu : (((B.tree J \ B.heavy J).card:ℝ) + 1) =
      (q.heavyClasses (B.heavy J) J).card + ((q.isolates J).card:ℝ) := by exact_mod_cast ht
  have hmt := card_le_card (q.mark_terminal_base J)
  have hv : ((clusters (q.indexed (B.heavy J ∪ o.edges 0)) J).card:ℝ) + 1 ≤
      (q.terminals J).card - ((q.marked J).card:ℝ) + q.endPenalty J := by
    have hh' : ((clusters (q.indexed (B.heavy J ∪ o.edges 0)) J).card:ℝ)+1 ≤
        max 2 (↑((q.terminals J).card - (q.marked J).card : ℕ) : ℝ) := by exact_mod_cast hg
    rw [Nat.cast_sub hmt] at hh'
    refine hh'.trans (max_le ?_ ?_)
    · unfold endPenalty
      linarith only [le_max_right (0:ℝ)
        (2 + ((q.marked J).card:ℝ) - (q.terminals J).card)]
    · exact le_add_of_nonneg_right (le_max_left _ _)
  unfold spare
  push_cast
  unfold BlockTrees.completionCap
  linarith only [hr,hu,hv]

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem net_component (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    P.blockNet A G J + B.refund J + qE*q.hardLoss J + q.directBudget J +
      0.04*P.groupsAt A J + 0.063*directCount B J ≤
      0.417*(q.cycles J:ℝ) + 0.256*((q.isolates J).card:ℝ) +
      0.365*q.endPenalty J - 0.379*(q.spare (B.heavy J) J:ℝ) -
      0.007*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) := by
  have h₁ := P.net_groups A G hx hq hj
  have h₂ := captured_direct (B:=B) hx hq hj
  have h₃ : ((q.marked J).card:ℝ) - (q.spare (B.heavy J) J:ℝ) -
      (((q.heavyClasses (B.heavy J) J).card:ℝ)-1) - q.endPenalty J ≤ directCount B J :=
    le_max_right _ _
  linarith only [h₁,h₂,h₃]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.net_component
