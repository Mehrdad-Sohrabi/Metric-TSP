import Reservations.PathAdvanceMixedPaid

/-!
# Marked isolates pay both orientations from the height increment

Sum the forward and paired charges over distinct ordinary vertices.
The three possible return charges are each at most 0.06 times δ.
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

theorem marked_bond_sum (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hw : W ∈ q.marked J) (wi : W ∈ q.isolates J) (hi : I ⊆ J ∩ q.ordinary) :
    (∑ U ∈ I, q.bond q.F U W) ≤ q.delta W (usable R.graph J W) := by
  obtain ⟨wj,wo,wl,h3,_⟩ := mem_filter.mp hw
  have he := (mem_filter.mp (mem_sdiff.mp wo).1).2.2.2.2.1
  have remaining := (q.other_mass hx hq (q.blocks.sub _ (mem_filter.mp hj).1)
    (mem_filter.mp hj).2 wj (q.only_neighbors hj wj wo) he wl Subset.rfl h3).1
  let L := I.filter fun U => (q.indexed q.F).Adj U W
  have sub : L ⊆ q.neighbors W \ usable R.graph J W := by
    intro U hu
    obtain ⟨hu,edge⟩ := mem_filter.mp hu
    have ordinary := (mem_inter.mp (hi hu)).2
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨q.ordinary_final ordinary,q.indexed_le Subset.rfl edge.symm⟩,
      fun h => disjoint_left.mp (mem_filter.mp wi).2 h ordinary⟩
  have eq : (∑ U ∈ L, q.bond q.F U W) = ∑ U ∈ I, q.bond q.F U W := by
    refine sum_subset (filter_subset _ _) fun U hu no => ?_
    exact ite_eq_right (fun h => no (mem_filter.mpr ⟨hu,h⟩))
  rw [← eq]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg sub (f:=pairSum x W)
    (fun _ _ _ => pairSum_nonneg hx.1 _ _)).trans remaining.le)
  refine sum_le_sum fun U _ => ?_
  rw [q.bond_rev q.F U W]
  exact q.bond_le hx _ _ _

namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)
open MissBatch (solo paired)

theorem solo_thirty {z : ℝ} (hz : 0 ≤ z) : solo z ≤ 0.30*z := by
  refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_right ?_ hz)
  norm_num [Paths.Price.bp,Paths.Price.eps,Column.f]

theorem paired_small_mark {z : ℝ} (hz : 0 ≤ z) (low : z ≤ 0.231) (k : ℕ) :
    paired k z ≤ 0.57*z := by
  have coeff : 0 ≤ 1+Paths.Global.T-0.57 ∧
      (1+Paths.Global.T-0.57)*0.231 ≤ ((Column.R:ℝ)-1) := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.R,Column.B,Column.f,Column.v,
      Column.zeta,Column.mu,Column.rho]
  refine (MissBatch.paired_le k z).trans (max_le (by positivity) ?_)
  linarith only [coeff.2,mul_le_mul_of_nonneg_left low coeff.1,
    mul_le_mul_of_nonneg_left (min_le_right (2*(Column.f:ℝ)) z) tariff_values.2.1]

theorem mixed_mark (hx : x ∈ subtourLP n) (hq : q.Full)
    (hw : W ∈ q.marked J) (wi : W ∈ q.isolates J) :
    A.combined W ≤ (Paths.Price.ν:ℝ)*q.delta W (usable R.graph J W) := by
  have hj := M.path.rel.1
  let z := q.delta W (usable R.graph J W)
  have nz : 0 ≤ z := (q.mark_delta hx hq hj hw).le
  have low : z ≤ 0.231 := by
    have mark := mul_nonneg Schedule.theta_pos.le (mem_filter.mp hw).2.2.2.2.le
    have bound : Schedule.D₀ ≤ (0.231:ℝ) := by norm_num [Schedule.D₀,Incidence.paperPolicy,Column.f,Column.theta]
    unfold z
    linarith only [mark,bound,q.mark_eq W (usable R.graph J W)]
  have bill (U) (hu : U ∈ A.contributors W) :
      A.fee U W ≤ 0.57*q.bond q.F U W + 0.06*z := by
    have us := (mem_filter.mp hu).1
    have nn := q.bond_nn hx q.F U W
    have lim := solo_thirty nn
    rw [fee]
    split
    next hr =>
      have ord : A.peer U ∈ J ∩ q.ordinary := mem_inter.mpr
        ⟨(mem_sdiff.mp (A.peer_away us)).1,(mem_filter.mp hr).2.1⟩
      have bound : q.bond q.F (A.peer U) W ≤ z := marked_ordinary_bond hx hq hj hw wi ord
      linarith only [nn,lim,bound,solo_thirty (q.bond_nn hx q.F (A.peer U) W)]
    linarith only [nn,lim,nz]
  have d (V) (hv : V ∈ M.traceDoubles) : M.doubleFee V W ≤ 0.57*q.bond q.F V W := by
    have nn := q.bond_nn hx q.F V W
    rw [doubleFee]
    split
    · exact paired_small_mark nn
        ((marked_ordinary_bond hx hq hj hw wi (M.sub (M.double_sub hv))).trans low) _
    exact mul_nonneg (by norm_num) nn
  have apart : Disjoint (A.contributors W) M.traceDoubles :=
    disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hv).2
      (mem_sdiff.mp (mem_filter.mp hu).1).1
  have base := marked_bond_sum hx hq hj hw wi (union_subset
    (show A.contributors W ⊆ J ∩ q.ordinary from fun _ hu => (A.picked (mem_filter.mp hu).1).owner)
    (show M.traceDoubles ⊆ J ∩ q.ordinary from fun _ hv => M.sub (M.double_sub hv)))
  rw [sum_union apart] at base
  have simple := sum_le_sum bill
  have other := sum_le_sum d
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at simple
  rw [← mul_sum] at other
  have few : ((A.contributors W).card:ℝ) ≤ 3 := by exact_mod_cast A.contributor_limit wi
  rw [combined,A.fee_total wi]
  unfold z at nz simple
  linarith only [simple,other,base,mul_le_mul_of_nonneg_right few nz,
    mul_le_mul_of_nonneg_right turnMark_limits.2.2.1 nz]

theorem mixed_height (hx : x ∈ subtourLP n) (hq : q.Full) :
    q.allMarks J + (∑ W ∈ q.isolates J ∩ q.marked J, A.combined W) ≤
      1.25*(∑ W ∈ q.marked J, q.height J W) := by
  have hj := M.path.rel
  rw [inter_comm,← filter_mem_eq_inter,sum_filter,allMarks,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun W hw => ?_
  rw [height,markValue,ite_eq_left hw,mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  refine add_le_add le_rfl ?_
  by_cases wi : W ∈ q.isolates J
  · rw [ite_eq_left wi,ite_eq_left (show q.active J ∧ q.isolate J W from
      ⟨hj.2.1,(mem_filter.mp wi).2⟩)]
    exact A.mixed_mark hx hq hw wi
  rw [ite_eq_right wi]
  split
  · exact mul_nonneg (by linarith only [turnMark_limits.2.2.1]) (q.mark_delta hx hq hj.1 hw).le
  exact le_rfl

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.mixed_height
