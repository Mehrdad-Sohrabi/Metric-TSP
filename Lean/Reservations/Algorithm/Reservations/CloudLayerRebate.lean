import Reservations.CloudLayerFees

/-! # A smaller fee at marked isolates

The endpoint of a reversal cannot own a double charge. Reserve its
bond from the remaining isolate mass and pay the double charge
separately. This keeps the total below 0.57 times the excess. -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H T : Labels q.final.card}

namespace BranchBatch.TracePlan
variable {M : q.BranchBatch H T J} (A : M.TracePlan)
open MissBatch (solo solo_nn betaFacts many_solos)

theorem peer_not_double (hx : x ∈ subtourLP n) (hq : q.Full)
    (hu : U ∈ M.traceSingles) : A.peer U ∉ M.traceDoubles := by
  intro hd
  have ho := M.sub (M.double_sub hd)
  obtain ⟨f,g,ne,eq,_⟩ := M.trace_pair hx hq hd
  have all : M.fiber (A.peer U) = q.linksAt H (A.peer U) := by
    have sub : M.fiber (A.peer U) ⊆ q.linksAt H (A.peer U) :=
      fun i hi => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hi).1).1,
        by rw [(M.assigned hi).labelEq];simp⟩
    refine eq_of_subset_of_card_le sub ?_
    rw [eq,card_pair ne]
    exact q.ordinary_small M.path.rel.1 M.path.base (mem_inter.mp ho).1 (mem_inter.mp ho).2
  have old : A.link U ∈ M.fiber (A.peer U) := by
    rw [all]
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp (A.member U hu)).1).1,
      by rw [(A.picked hu).labelEq];simp⟩
  exact (A.picked hu).adj.ne
    ((mem_filter.mp (A.member U hu)).2.symm.trans (mem_filter.mp old).2)

theorem double_isolate (hx : x ∈ subtourLP n) (hq : q.Full)
    (hw : W ∈ q.marked J) (wi : W ∈ q.isolates J)
    (hv : V ∈ M.traceDoubles) (wv : W ∈ q.pendantSet H T J V) :
    A.combined W ≤ 0.57*q.delta W (usable R.graph J W) := by
  have hj := M.path.rel.1
  let z := q.delta W (usable R.graph J W)
  have low : z ≤ 0.231 := by
    have mark := mul_nonneg Schedule.theta_pos.le (mem_filter.mp hw).2.2.2.2.le
    have bound : Schedule.D₀ ≤ (0.231:ℝ) := by
      norm_num [Schedule.D₀,Incidence.paperPolicy,Column.f,Column.theta]
    unfold z
    linarith only [mark,bound,q.mark_eq W (usable R.graph J W)]
  have vo := M.sub (M.double_sub hv)
  have cap : q.bond q.F V W ≤ z := marked_ordinary_bond hx hq hj hw wi vo
  have away : V ∉ A.contributors W := fun h =>
    (mem_sdiff.mp hv).2 (mem_sdiff.mp (mem_filter.mp h).1).1
  have lim := A.foreign_limit wi wv
  rw [erase_eq_of_notMem away] at lim
  have two : ((A.contributors W).card:ℝ) ≤ 2 := by exact_mod_cast lim
  have base := marked_bond_sum hx hq hj hw wi (insert_subset vo
    (show A.contributors W ⊆ J ∩ q.ordinary from fun _ hu => (A.picked (mem_filter.mp hu).1).owner))
  rw [sum_insert away] at base
  have bill (U) (hu : U ∈ A.contributors W) :
      A.fee U W ≤ 0.30*q.bond q.F U W + 0.06*(z-q.bond q.F V W) := by
    have us := (mem_filter.mp hu).1
    have nn := q.bond_nn hx q.F U W
    have lim := solo_thirty nn
    rw [fee]
    split
    next hr =>
      have ord : A.peer U ∈ J ∩ q.ordinary := mem_inter.mpr
        ⟨(mem_sdiff.mp (A.peer_away us)).1,(mem_filter.mp hr).2.1⟩
      have ne : V ≠ A.peer U := fun h => A.peer_not_double hx hq us (h ▸ hv)
      have bound := marked_bond_sum hx hq hj hw wi (insert_subset vo (singleton_subset_iff.mpr ord))
      rw [sum_pair ne] at bound
      unfold z
      linarith only [nn,lim,bound,solo_thirty (q.bond_nn hx q.F (A.peer U) W)]
    linarith only [nn,lim,cap]
  have simple := sum_le_sum bill
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at simple
  have eq := M.paired_demand hv wv
  change M.receipts W + (∑ U ∈ M.traceDoubles, M.doubleFee U W) = _ at eq
  rw [combined,A.fee_total wi,add_left_cancel eq]
  have other := paired_small_mark (q.bond_nn hx q.F V W) (cap.trans low)
    (q.pendantSet H T J V).card
  have nn := sub_nonneg.mpr cap
  unfold z at nn simple
  linarith only [simple,other,base,nn,mul_le_mul_of_nonneg_right two nn]

theorem rescued_isolate (hx : x ∈ subtourLP n) (hq : q.Full)
    (hw : W ∈ q.marked J) (wi : W ∈ q.isolates J) :
    A.combined W + A.rescuedFee W ≤ 0.57*q.delta W (usable R.graph J W) := by
  by_cases host : ∃ D ∈ M.traceDoubles, W ∈ q.pendantSet H T J D
  · rw [A.rescued_zero wi host,add_zero]
    obtain ⟨V,hv,wv⟩ := host
    exact A.double_isolate hx hq hw wi hv wv
  rw [A.rescued_singles wi host]
  have hj := M.path.rel.1
  let z := q.delta W (usable R.graph J W)
  have nz : 0 ≤ z := (q.mark_delta hx hq hj hw).le
  have bill (U) (hu : U ∈ A.contributors W) :
      A.restoredFee U W ≤ 0.30*q.bond q.F U W + 0.06*z := by
    have us := (mem_filter.mp hu).1
    have nn := q.bond_nn hx q.F U W
    have lim := solo_thirty nn
    by_cases hit : U ∈ A.rescued
    · rw [A.restored_single hit]
      linarith only [lim,nz]
    rw [restoredFee,ite_eq_right hit,add_zero,fee]
    split
    next hr =>
      have ord : A.peer U ∈ J ∩ q.ordinary := mem_inter.mpr
        ⟨(mem_sdiff.mp (A.peer_away us)).1,(mem_filter.mp hr).2.1⟩
      have bound : q.bond q.F (A.peer U) W ≤ z := marked_ordinary_bond hx hq hj hw wi ord
      linarith only [nn,lim,bound,solo_thirty (q.bond_nn hx q.F (A.peer U) W)]
    linarith only [nn,lim,nz]
  have base := marked_bond_sum hx hq hj hw wi
    (show A.contributors W ⊆ J ∩ q.ordinary from fun _ hu => (A.picked (mem_filter.mp hu).1).owner)
  have simple := sum_le_sum bill
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at simple
  have few : ((A.contributors W).card:ℝ) ≤ 3 := by exact_mod_cast A.contributor_limit wi
  unfold z at nz simple
  linarith only [simple,base,nz,mul_le_mul_of_nonneg_right few nz]

def isoExcess (q : Schedule R R.children) (J : Finset (Piece n)) :=
  ∑ W ∈ q.isolates J ∩ q.marked J, q.delta W (usable R.graph J W)

theorem rebate_height (hx : x ∈ subtourLP n) (hq : q.Full) :
    q.allMarks J + (∑ W ∈ q.isolates J ∩ q.marked J, (A.combined W + A.rescuedFee W)) +
      0.18*isoExcess q J ≤ 1.25*(∑ W ∈ q.marked J, q.height J W) := by
  have hj := M.path.rel
  rw [isoExcess,mul_sum,add_assoc,← sum_add_distrib,inter_comm,← filter_mem_eq_inter,
    sum_filter,allMarks,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun W hw => ?_
  rw [height,markValue,ite_eq_left hw,mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  refine add_le_add le_rfl ?_
  by_cases wi : W ∈ q.isolates J
  · rw [ite_eq_left wi,ite_eq_left (show q.active J ∧ q.isolate J W from
      ⟨hj.2.1,(mem_filter.mp wi).2⟩)]
    have h := (q.mark_delta hx hq hj.1 hw).le
    linarith only [A.rescued_isolate hx hq hw wi,h,
      mul_le_mul_of_nonneg_right turnMark_limits.2.2.1 h]
  rw [ite_eq_right wi]
  split
  · exact mul_nonneg (by linarith only [turnMark_limits.2.2.1]) (q.mark_delta hx hq hj.1 hw).le
  exact le_rfl

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.rebate_height
