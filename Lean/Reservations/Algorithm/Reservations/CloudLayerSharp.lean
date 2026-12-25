import Reservations.CloudLayerAffine
import Reservations.CloudLayerRebate

/-! # Full value of the marked-isolate rank

Pay 0.06 of each marked isolate's excess on each of its three direct
incidences. The 0.57 fee bound leaves this amount available on the
same maximal star assignment, including all rescued fees. -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}

open BranchBatch.TracePlan (isoExcess)
namespace Orientation
variable (o : q.Orientation H J)

private def excessBonus (U V : Piece n) :=
  markedExtra x U V + if U ∈ q.isolates J then 0.06*q.delta U (usable R.graph J U) else 0

private theorem excess_edge (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (he : e ∈ q.directEdges H J) :
    Paths.Graphic.charge 0.856 1.140 0.333 (o.price e) ≤
      q.cap e + excessBonus (q:=q) (J:=J) (o.fromMark e) (o.toward e) := by
  obtain ⟨hu,hv,_,eq,_⟩ := o.valid _ he
  have h : o.price e ≤ 0.292 := (q.height_range hx hq hj (o.fromMark e)).2.trans
    (by norm_num [Column.ell])
  have cap : (0.856+1.140)*o.price e ≤ 0.856*o.price e+0.333 := by linarith only [h]
  rw [Paths.Graphic.charge_eq,max_eq_right cap,excessBonus]
  split
  · rw [Schedule.cap,q.oriented_mass eq,←add_assoc]
    exact isolated_affine hx hq hj hu hv
  next no =>
    rw [add_zero,Schedule.cap,q.oriented_mass eq]
    exact nonisolated_affine hx hq hj hu no hv

private theorem excess_nn (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ q.marked J) (hv : V ∈ usable R.graph J U) :
    0 ≤ excessBonus (q:=q) (J:=J) U V :=
  add_nonneg (q.marked_extra_nn hx hq (mem_sdiff.mp (q.marked_source hj hu hv)).1)
    (ite_nonneg (mul_nonneg (by norm_num) (q.mark_delta hx hq hj hu).le) le_rfl)

theorem excess_integral (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (ht : Covers T (q.blockEdges J) H q.cap)
    (demand : q.Assignments J S) (k ω fee : ℝ)
    (price : ∀ o : q.Orientation H J, ∀ w : ℝ, k*count (q.marked J) (q.height J) w ≤
      0.856*rank H (o.edges w)+1.140*rank (H ∪ S) (o.edges w)+fee +
      ω*count (q.isolates J ∩ q.marked J) (q.height J) w) :
    k*(∑ W ∈ q.marked J, q.height J W) + (∑ e ∈ S, mixedDebt (Incidence.mass x q.U e)) ≤
    (∑ e ∈ T \ H, q.cap e) + q.directBudget J + (Column.ell:ℝ)*fee +
      ω*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) + 0.18*isoExcess q J := by
  obtain ⟨o⟩ := q.orientation H hx hq hj.1
  let b := excessBonus (q:=q) (J:=J)
  have net := ht.direct_ends (α:=0.856) (β:=1.140) (k:=k) (C:=0.333)
    (ω:=ω) (d:=fun e => mixedDebt (Incidence.mass x q.U e))
    (b:=fun e => b (o.fromMark e) (o.toward e)) (fee:=fee)
    (demand.setting hj.1 hh) o.price (q.marked J) (q.height J)
    (q.isolates J ∩ q.marked J) (q.height J)
    (show 0 ≤ (Column.ell:ℝ) by norm_num [Column.ell])
    (fun i _ => q.height_range hx hq hj.1 i) (fun i _ => q.height_range hx hq hj.1 i)
    (fun e _ => q.height_range hx hq hj.1 (o.fromMark e))
    (by norm_num) (fun e _ => q.cap_nn hx e)
    (fun e he => excess_nn hx hq hj.1 (o.valid _ he).1 (o.valid _ he).2.1)
    (fun _ _ => min_le_right _ _) (fun _ _ => min_le_left _ _)
    (fun _ he => o.excess_edge hx hq hj.1 he) (fun w _ _ => price o w)
  have bills : (∑ e ∈ q.directEdges H J, b (o.fromMark e) (o.toward e)) ≤
      ∑ U ∈ q.marked J, ∑ V ∈ usable R.graph J U, b U V :=
    sigma_charge (q.directEdges H J) (q.marked J) (usable R.graph J) o.pair b o.inj
      (fun _ he => ⟨(o.valid _ he).1,(o.valid _ he).2.1⟩)
      (fun _ hu _ hv => excess_nn hx hq hj.1 hu hv)
  have total : (∑ U ∈ q.marked J, ∑ V ∈ usable R.graph J U, b U V) = q.directBudget J +
      0.18*isoExcess q J := by
    rw [isoExcess,inter_comm,← filter_mem_eq_inter,sum_filter,directBudget,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun U hu => ?_
    dsimp only [b,excessBonus]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,(mem_filter.mp hu).2.2.2.1]
    split <;> push_cast <;> ring
  linarith only [net,bills,total]

end Orientation

namespace BranchBatch.TracePlan
variable {B : q.BlockTrees} {N : q.BranchBatch (B.heavy J) T J} (C : N.TracePlan)

theorem rebate_forest (hx : x ∈ subtourLP n) (hq : q.Full) (k ω fee : ℝ)
    (price : ∀ (S : Labels q.final.card) (_ : q.Assignments J S)
      (o : q.Orientation (B.heavy J) J) (w : ℝ),
      k*count (q.marked J) (q.height J) w ≤
      0.856*rank (B.heavy J) (o.edges w) + 1.140*rank (B.heavy J ∪ S) (o.edges w) +
      fee + ω*count (q.isolates J ∩ q.marked J) (q.height J) w) :
    (∑ W ∈ q.isolates J, (C.combined W + C.rescuedFee W)) + q.allMarks J +
      (k-ω-1.25)*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) ≤
    B.completionCap J + q.directBudget J + (Column.ell:ℝ)*fee + (1.25-k)*q.endHeight J := by
  have hj := N.path.rel
  obtain ⟨S,g,p,_,top,eq⟩ := maximal_assignments hj
  have paid := Orientation.excess_integral hx hq hj N.path.base (B.best _ (mem_filter.mp hj.1).1)
    g k ω fee (price S g)
  rw [←eq] at paid
  have stars : (∑ W ∈ q.isolates J \ q.marked J, (C.combined W + C.rescuedFee W)) ≤
      ∑ W ∈ q.isolates J \ q.marked J, mixedDebt (q.bond q.F (p W) W) :=
    sum_le_sum fun W hw => C.rescued_cap (mem_sdiff.mp hw).1 (q.bond_nn hx ..) (top W)
  have splitMarks := sum_inter_add_sum_sdiff (q.marked J) (q.isolates J) (q.height J)
  rw [inter_comm] at splitMarks
  rw [←sum_inter_add_sum_sdiff (q.isolates J) (q.marked J)]
  unfold BlockTrees.completionCap endHeight
  linarith only [stars,C.rebate_height hx hq,paid,splitMarks,
    congrArg (fun z : ℝ => k*z) splitMarks]

end BranchBatch.TracePlan
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.TracePlan.rebate_forest
