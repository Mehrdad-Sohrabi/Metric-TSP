import Reservations.PathAdvanceSeriesLayer
import Reservations.CloudLayerCases

/-! # Sharp integration for acyclic discounted profiles

The second coefficient 1.140 costs at most 0.33288 at any mark,
which fits the existing 0.333 star cap. The proof of the charge
follows the affine estimate of PathAdvanceEndRanks. -/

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

private def layerBonus (U V : Piece n) :=
  markedExtra x U V + if U ∈ q.isolates J then 0.106*q.height J U else 0

private theorem layer_edge (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (he : e ∈ q.directEdges H J) :
    Paths.Graphic.charge 0.856 1.140 0.333 (o.price e) ≤
      q.cap e + layerBonus (q:=q) (J:=J) (o.fromMark e) (o.toward e) := by
  obtain ⟨hu,hv,_,eq,_⟩ := o.valid _ he
  have h : o.price e ≤ 0.292 := (q.height_range hx hq hj (o.fromMark e)).2.trans
    (by norm_num [Column.ell])
  have cap : (0.856+1.140)*o.price e ≤ 0.856*o.price e+0.333 := by linarith only [h]
  rw [Paths.Graphic.charge_eq,max_eq_right cap,layerBonus]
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

private theorem layer_nn (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ q.marked J) (hv : V ∈ usable R.graph J U) :
    0 ≤ layerBonus (q:=q) (J:=J) U V :=
  add_nonneg (q.marked_extra_nn hx hq (mem_sdiff.mp (q.marked_source hj hu hv)).1)
    (ite_nonneg (mul_nonneg (by norm_num) (q.height_range hx hq hj U).1) le_rfl)

theorem sharp_integral (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (ht : Covers T (q.blockEdges J) H q.cap)
    (demand : q.Assignments J S) (k ω fee : ℝ)
    (price : ∀ o : q.Orientation H J, ∀ w : ℝ, k*count (q.marked J) (q.height J) w ≤
      0.856*rank H (o.edges w)+1.140*rank (H ∪ S) (o.edges w)+fee +
      ω*count (q.isolates J ∩ q.marked J) (q.height J) w) :
    k*(∑ W ∈ q.marked J, q.height J W) + (∑ e ∈ S, mixedDebt (Incidence.mass x q.U e)) ≤
    (∑ e ∈ T \ H, q.cap e) + q.directBudget J + (Column.ell:ℝ)*fee +
      (ω+0.318)*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) := by
  obtain ⟨o⟩ := q.orientation H hx hq hj.1
  let b := layerBonus (q:=q) (J:=J)
  have net := ht.direct_ends (α:=0.856) (β:=1.140) (k:=k) (C:=0.333)
    (ω:=ω) (d:=fun e => mixedDebt (Incidence.mass x q.U e))
    (b:=fun e => b (o.fromMark e) (o.toward e)) (fee:=fee)
    (demand.setting hj.1 hh) o.price (q.marked J) (q.height J)
    (q.isolates J ∩ q.marked J) (q.height J)
    (show 0 ≤ (Column.ell:ℝ) by norm_num [Column.ell])
    (fun i _ => q.height_range hx hq hj.1 i) (fun i _ => q.height_range hx hq hj.1 i)
    (fun e _ => q.height_range hx hq hj.1 (o.fromMark e))
    (by norm_num) (fun e _ => q.cap_nn hx e)
    (fun e he => layer_nn hx hq hj.1 (o.valid _ he).1 (o.valid _ he).2.1)
    (fun _ _ => min_le_right _ _) (fun _ _ => min_le_left _ _)
    (fun _ he => o.layer_edge hx hq hj.1 he) (fun w _ _ => price o w)
  have bills : (∑ e ∈ q.directEdges H J, b (o.fromMark e) (o.toward e)) ≤
      ∑ U ∈ q.marked J, ∑ V ∈ usable R.graph J U, b U V :=
    sigma_charge (q.directEdges H J) (q.marked J) (usable R.graph J) o.pair b o.inj
      (fun _ he => ⟨(o.valid _ he).1,(o.valid _ he).2.1⟩)
      (fun _ hu _ hv => layer_nn hx hq hj.1 hu hv)
  have total : (∑ U ∈ q.marked J, ∑ V ∈ usable R.graph J U, b U V) = q.directBudget J +
      0.318*(∑ W ∈ q.isolates J ∩ q.marked J, q.height J W) := by
    rw [inter_comm,← filter_mem_eq_inter,sum_filter,directBudget,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun U hu => ?_
    dsimp only [b,layerBonus]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,(mem_filter.mp hu).2.2.2.1]
    split <;> push_cast <;> ring
  linarith only [net,bills,total]

theorem profile_layer (g : q.Assignments J S) (hj : q.relevant J)
    (hh : Forest H (q.heavyPool J)) (many : 2 ≤ (q.isolates J \ q.marked J).card)
    (ha : q.spare H J = 0) {d : ℕ} {fee : ℤ}
    (shape : feeProfile (q.heavyClasses H J).card d fee)
    (w : ℝ) (strong : o.risk S d w → 3*(d:ℤ)+4 ≤ 2*((q.heavyClasses H J).card:ℤ) +
      (q.countedIsolates J w).card + (q.uncountedHeavy J w).card) :
    1.212*count (q.marked J) (q.height J) w ≤
      0.856*rank H (o.edges w)+1.140*rank (H ∪ S) (o.edges w)+0.001*(fee:ℝ) +
      (-0.426)*count (q.isolates J ∩ q.marked J) (q.height J) w := by
  have hu : 2 ≤ (q.uncounted J w).card := by
    refine many.trans (card_le_card fun W hw => ?_)
    obtain ⟨wi,wm⟩ := mem_sdiff.mp hw
    exact mem_sdiff.mpr ⟨(mem_filter.mp wi).1,fun h => wm (mem_filter.mp h).1⟩
  have r := o.R1 g hj.1 hh hu (o.imageOK hj.1 hh g w)
  dsimp only at r
  rw [ha,sub_zero] at r
  unfold risk at strong
  rw [ha,mul_zero,zero_add,mul_zero,add_zero] at strong
  have bound := rank_profile shape
    (Int.natCast_nonneg (q.countedIsolates J w).card)
    (Int.natCast_nonneg (q.uncountedHeavy J w).card) r.1 r.2 strong
  unfold surplus at bound
  have iso : count (q.isolates J ∩ q.marked J) (q.height J) w =
      ((q.countedIsolates J w).card:ℝ) := by
    have eq : ((q.isolates J ∩ q.marked J).filter fun W => w ≤ q.height J W) =
        q.countedIsolates J w := by
      ext W
      simp only [mem_filter,mem_inter,countedIsolates,counted,and_assoc]
    rw [Paths.Graphic.count,eq]
  have h := (Int.cast_le (R:=ℝ)).mpr bound
  rw [o.rB_eq hj.1 hh w,o.rS_eq g hj.1 hh w,iso,q.counted_total hj.1 hh w,ha]
  push_cast at h ⊢
  linarith only [h]

end Orientation
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Orientation.sharp_integral
#print axioms Reservations.Bands.Region.Schedule.Orientation.profile_layer
