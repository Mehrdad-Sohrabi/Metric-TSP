import Reservations.PathAdvancePairTurns

/-! # Reclaim the last fifth of each skipped fee reached by a reversal

The extra fifth completes a single charge, so it can be included for
all such sources simultaneously. If a double charge owns an isolate,
no extra charge reaches it. The same argument applies to every marked
isolate, keeping the original height allowance. -/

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

def rescued := A.skipped ∩ A.reversals.image A.peer

def rescuedFee (W : Piece n) :=
  ∑ U ∈ A.rescued, 0.2*solo (q.bond q.F U W)

def restoredFee (U W : Piece n) :=
  A.fee U W + if U ∈ A.rescued then 0.2*solo (q.bond q.F U W) else 0

theorem restored_single (hu : U ∈ A.rescued) (W : Piece n) :
    A.restoredFee U W = solo (q.bond q.F U W) := by
  rw [restoredFee,ite_eq_left hu,fee,ite_eq_right (mem_sdiff.mp (mem_inter.mp hu).1).2]
  ring

theorem rescued_zero (wi : W ∈ q.isolates J)
    (host : ∃ D ∈ M.traceDoubles, W ∈ q.pendantSet H T J D) : A.rescuedFee W = 0 := by
  obtain ⟨D,hd,wd⟩ := host
  refine sum_eq_zero fun U hu => ?_
  obtain ⟨us,hit⟩ := mem_inter.mp hu
  obtain ⟨V,hv,rfl⟩ := mem_image.mp hit
  have no : W ∉ q.neighbors (A.peer V) :=
    fun h => A.no_double_target hv (mem_sdiff.mp us).1 wi h D hd wd
  rw [A.absent wi no,mul_zero]

theorem rescued_singles (wi : W ∈ q.isolates J)
    (no : ¬ ∃ D ∈ M.traceDoubles, W ∈ q.pendantSet H T J D) :
    A.combined W + A.rescuedFee W = ∑ U ∈ A.contributors W, A.restoredFee U W := by
  push Not at no
  rw [combined,A.fee_total wi,sum_eq_zero (f:=fun V => M.doubleFee V W)
    (fun V hv => ite_eq_right (no V hv)),add_zero]
  unfold restoredFee rescuedFee
  rw [sum_add_distrib,←sum_filter]
  congr 1
  symm
  refine sum_subset ?_ ?_
  · intro U hu
    exact (mem_filter.mp hu).2
  intro U hu out
  have noedge : W ∉ q.neighbors U := fun h =>
    out (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hu).1).1,.inl h⟩,hu⟩)
  rw [A.absent wi noedge,mul_zero]

theorem rescued_cap (wi : W ∈ q.isolates J)
    {z : ℝ} (nn : 0 ≤ z) (top : ∀ P ∈ J ∩ q.ordinary, q.bond q.F P W ≤ z) :
    A.combined W + A.rescuedFee W ≤ mixedDebt z := by
  by_cases host : ∃ D ∈ M.traceDoubles, W ∈ q.pendantSet H T J D
  · rw [A.rescued_zero wi host,add_zero]
    exact le_min (A.combined_cap wi nn top) (A.combined_peak wi nn top)
  rw [A.rescued_singles wi host]
  have each (U) (hu : U ∈ A.contributors W) : A.restoredFee U W ≤ solo z := by
    by_cases hit : U ∈ A.rescued
    · rw [A.restored_single hit]
      exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
        (top U (A.picked (mem_filter.mp hu).1).owner) betaFacts.2.1)
    rw [restoredFee,ite_eq_right hit,add_zero]
    exact (A.fee_upper wi hu nn top).1
  have bill := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at bill
  have lim : ((A.contributors W).card:ℝ) ≤ 3 := by exact_mod_cast A.contributor_limit wi
  have upper : 3.4*solo z ≤ mixedDebt z := by
    refine le_min ?_ (many_solos nn)
    have bound : solo z ≤ (Paths.Price.eps:ℝ) := min_le_left _ _
    norm_num [Paths.Price.eps] at bound
    linarith only [bound]
  linarith only [bill,mul_le_mul_of_nonneg_right lim (solo_nn nn),solo_nn nn,upper]

theorem rescued_mark (hx : x ∈ subtourLP n) (hq : q.Full)
    (hw : W ∈ q.marked J) (wi : W ∈ q.isolates J) :
    A.combined W + A.rescuedFee W ≤ (Paths.Price.ν:ℝ)*q.delta W (usable R.graph J W) := by
  by_cases host : ∃ D ∈ M.traceDoubles, W ∈ q.pendantSet H T J D
  · rw [A.rescued_zero wi host,add_zero]
    exact A.mixed_mark hx hq hw wi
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
  linarith only [simple,base,nz,mul_le_mul_of_nonneg_right few nz,
    mul_le_mul_of_nonneg_right turnMark_limits.2.2.1 nz]

theorem rescued_height (hx : x ∈ subtourLP n) (hq : q.Full) :
    q.allMarks J + (∑ W ∈ q.isolates J ∩ q.marked J, (A.combined W + A.rescuedFee W)) ≤
      1.25*(∑ W ∈ q.marked J, q.height J W) := by
  have hj := M.path.rel
  rw [inter_comm,← filter_mem_eq_inter,sum_filter,allMarks,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun W hw => ?_
  rw [height,markValue,ite_eq_left hw,mul_div_cancel₀ _ (by norm_num : (1.25:ℝ) ≠ 0)]
  refine add_le_add le_rfl ?_
  by_cases wi : W ∈ q.isolates J
  · rw [ite_eq_left wi,ite_eq_left (show q.active J ∧ q.isolate J W from
      ⟨hj.2.1,(mem_filter.mp wi).2⟩)]
    exact A.rescued_mark hx hq hw wi
  rw [ite_eq_right wi]
  split
  · exact mul_nonneg (by linarith only [turnMark_limits.2.2.1]) (q.mark_delta hx hq hj.1 hw).le
  exact le_rfl

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.rescued_cap
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.rescued_height
