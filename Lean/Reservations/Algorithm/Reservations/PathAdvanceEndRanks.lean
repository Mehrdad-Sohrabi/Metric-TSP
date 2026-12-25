import Reservations.PathAdvanceEndAffine

/-! # Keeping the unpaid part of end height in the two-rank calculation
Use the R1 inequalities with coefficients 0.668 and 0.094. Each marked
isolate can pay the higher first rate at each of its three incidences. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 780000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H S T : Labels q.final.card} {e : Label q.final.card}

namespace Orientation
variable (o : q.Orientation H J)

private def liftBonus (U V : Piece n) :=
  markedExtra x U V + if U ∈ q.isolates J then 0.106*q.height J U else 0

private theorem lifted_edge (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (he : e ∈ q.directEdges H J) :
    Paths.Graphic.charge 0.856 1.138 0.333 (o.price e) ≤
      q.cap e + liftBonus (q:=q) (J:=J) (o.fromMark e) (o.toward e) := by
  obtain ⟨hu,hv,_,eq,_⟩ := o.valid _ he
  have h : o.price e ≤ 0.292 := (q.height_range hx hq hj (o.fromMark e)).2.trans
    (by norm_num [Column.ell])
  have cap : (0.856+1.138)*o.price e ≤ 0.856*o.price e+0.333 := by linarith only [h]
  rw [Paths.Graphic.charge_eq,max_eq_right cap,liftBonus]
  split
  · have low := o.mixed_edge hx hq hj he
    rw [Paths.Graphic.charge_eq] at low
    have lower := (le_max_right _ _).trans low
    unfold price bonus at lower
    unfold price
    linarith only [lower]
  next no =>
    rw [add_zero,Schedule.cap,q.oriented_mass eq]
    exact nonisolated_affine hx hq hj hu no hv

private theorem lifted_nn (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ q.marked J) (hv : V ∈ usable R.graph J U) :
    0 ≤ liftBonus (q:=q) (J:=J) U V :=
  add_nonneg (q.marked_extra_nn hx hq (mem_sdiff.mp (q.marked_source hj hu hv)).1)
    (ite_nonneg (mul_nonneg (by norm_num) (q.height_range hx hq hj U).1) le_rfl)

theorem lifted_layer (demand : q.Assignments J S) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (many : 2 ≤ (q.isolates J \ q.marked J).card) (w : ℝ) :
    0.95*count (q.marked J) (q.height J) w ≤
      0.856*rank H (o.edges w)+1.138*rank (H ∪ S) (o.edges w)+1.044*(q.spare H J:ℝ) +
      (-0.95)*count (q.isolates J ∩ q.marked J) (q.height J) w := by
  have hu : 2 ≤ (q.uncounted J w).card := by
    refine many.trans (card_le_card fun W hw => ?_)
    obtain ⟨wi,wm⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨(mem_filter.mp wi).1,fun h => wm (mem_filter.mp h).1⟩
  have r := o.R1 demand hj.1 hh hu (o.imageOK hj.1 hh demand w)
  dsimp only [surplus] at r
  have first := (Int.cast_le (R:=ℝ)).mpr r.1
  have second := (Int.cast_le (R:=ℝ)).mpr r.2
  have iso : count (q.isolates J ∩ q.marked J) (q.height J) w =
      ((q.countedIsolates J w).card:ℝ) := by
    have eq : ((q.isolates J ∩ q.marked J).filter fun W => w ≤ q.height J W) =
        q.countedIsolates J w := by
      ext W
      simp only [mem_filter,mem_inter,countedIsolates,counted,and_assoc]
    rw [Paths.Graphic.count,eq]
  rw [o.rB_eq hj.1 hh w,o.rS_eq demand hj.1 hh w,iso,q.counted_total hj.1 hh w]
  push_cast at first second ⊢
  linarith only [first,second]

theorem affine_integral (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (ht : Covers T (q.blockEdges J) H q.cap)
    (demand : q.Assignments J S) (k ω fee : ℝ)
    (price : ∀ o : q.Orientation H J, ∀ w : ℝ, k*count (q.marked J) (q.height J) w ≤
      0.856*rank H (o.edges w)+1.138*rank (H ∪ S) (o.edges w)+fee +
      ω*count (q.isolates J ∩ q.marked J) (q.height J) w) :
    k*(∑ W ∈ q.marked J, q.height J W) + (∑ e ∈ S, mixedDebt (Incidence.mass x q.U e)) ≤
    (∑ e ∈ T \ H, q.cap e) + q.directBudget J + (Column.ell:ℝ)*fee +
      (ω+0.318)*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) := by
  obtain ⟨o⟩ := q.orientation H hx hq hj.1
  let b := liftBonus (q:=q) (J:=J)
  have net := ht.direct_ends (α:=0.856) (β:=1.138) (k:=k) (C:=0.333)
    (ω:=ω) (d:=fun e => mixedDebt (Incidence.mass x q.U e))
    (b:=fun e => b (o.fromMark e) (o.toward e)) (fee:=fee)
    (demand.setting hj.1 hh) o.price (q.marked J) (q.height J)
    (q.isolates J ∩ q.marked J) (q.height J)
    (show 0 ≤ (Column.ell:ℝ) by norm_num [Column.ell])
    (fun i _ => q.height_range hx hq hj.1 i) (fun i _ => q.height_range hx hq hj.1 i)
    (fun e _ => q.height_range hx hq hj.1 (o.fromMark e))
    (by norm_num) (fun e _ => q.cap_nn hx e)
    (fun e he => lifted_nn hx hq hj.1 (o.valid _ he).1 (o.valid _ he).2.1)
    (fun _ _ => min_le_right _ _) (fun _ _ => min_le_left _ _)
    (fun _ he => o.lifted_edge hx hq hj.1 he) (fun w _ _ => price o w)
  have bills : (∑ e ∈ q.directEdges H J, b (o.fromMark e) (o.toward e)) ≤
      ∑ U ∈ q.marked J, ∑ V ∈ usable R.graph J U, b U V :=
    sigma_charge (q.directEdges H J) (q.marked J) (usable R.graph J) o.pair b o.inj
      (fun _ he => ⟨(o.valid _ he).1,(o.valid _ he).2.1⟩)
      (fun _ hu _ hv => lifted_nn hx hq hj.1 hu hv)
  have total : (∑ U ∈ q.marked J, ∑ V ∈ usable R.graph J U, b U V) = q.directBudget J +
      0.318*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) := by
    rw [inter_comm,← filter_mem_eq_inter,sum_filter,directBudget,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun U hu => ?_
    dsimp only [b,liftBonus]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,(mem_filter.mp hu).2.2.2.1]
    split <;> push_cast <;> ring
  linarith only [net,bills,total]

theorem lifted_integral (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (ht : Covers T (q.blockEdges J) H q.cap)
    (many : 2 ≤ (q.isolates J \ q.marked J).card) (demand : q.Assignments J S) :
    1.25*(∑ W ∈ q.marked J, q.height J W) +
      (∑ e ∈ S, mixedDebt (Incidence.mass x q.U e)) +
      0.332*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) ≤
    (∑ e ∈ T \ H, q.cap e) + q.directBudget J + 0.305*(q.spare H J:ℝ) + 0.3*q.endHeight J := by
  have net := affine_integral hx hq hj hh ht demand 0.95 (-0.95) (1.044*(q.spare H J:ℝ))
    (fun o => o.lifted_layer demand hj hh many)
  have nn : 0 ≤ (q.spare H J:ℝ) := by exact_mod_cast q.spare_nn hj.1 hh (q.relevant_two hj)
  have fee := mul_le_mul_of_nonneg_right
    (show (Column.ell:ℝ)*1.044 ≤ 0.305 by norm_num [Column.ell]) nn
  have splitMarks := sum_inter_add_sum_sdiff (q.marked J) (q.isolates J) (q.height J)
  rw [inter_comm] at splitMarks
  unfold endHeight
  linarith only [net,fee,splitMarks]

end Orientation
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Orientation.lifted_integral
