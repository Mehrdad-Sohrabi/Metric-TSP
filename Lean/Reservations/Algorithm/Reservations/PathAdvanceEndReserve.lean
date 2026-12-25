import Reservations.PathAdvanceMixedClose
import Reservations.PathEndIntegral

/-!
# Lower end payment from §6

Choose one first ordinary neighbour at each marked non-isolate.
Each ordinary vertex pays at most twice. The hard-loss credit is
therefore sufficient for the loss part. Only acyclic blocks have
a bridge credit to cover terminal excess.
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

def endHeight (q : Schedule R R.children) (J : Finset (Piece n)) :=
  ∑ W ∈ q.marked J \ q.isolates J, q.height J W

def endRemainder (q : Schedule R R.children) (J : Finset (Piece n)) : ℝ :=
  if q.cycles J = 0 then 0 else
    0.03275*(∑ W ∈ q.marked J \ q.isolates J, (cutSum x W - 2))

theorem end_remainder_cap (q : Schedule R R.children) (J : Finset (Piece n)) :
    q.endRemainder J ≤ 0.0093*(((q.marked J \ q.isolates J).card):ℝ) := by
  rw [endRemainder]
  split
  · positivity
  have each (W) (hw : W ∈ q.marked J \ q.isolates J) : cutSum x W - 2 ≤ 0.283 := by
    have ho := (mem_filter.mp (mem_sdiff.mp hw).1).2.1
    exact (mem_filter.mp (mem_sdiff.mp ho).1).2.2.2.2.1.trans
      (by norm_num [Incidence.paperPolicy,Column.y])
  have h := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at h
  linarith only [h,Nat.cast_nonneg (α:=ℝ) (q.marked J \ q.isolates J).card]

theorem end_first (hw : W ∈ q.marked J \ q.isolates J) :
    ∃ U, U ∈ usable R.graph J W ∧ U ∈ q.ordinary := by
  have no : ¬Disjoint (usable R.graph J W) q.ordinary := fun h =>
    (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨q.mark_terminal_base J (mem_sdiff.mp hw).1,h⟩)
  exact not_disjoint_iff.mp no

theorem end_loss (hx : x ∈ subtourLP n) (hj : q.relevant J)
    (p : Piece n → Piece n) (hp : ∀ W ∈ q.marked J \ q.isolates J,
      p W ∈ usable R.graph J W ∧ p W ∈ q.ordinary) :
    (∑ W ∈ q.marked J \ q.isolates J, q.loss (p W)) ≤ 2*q.hardLoss J := by
  rw [q.hard_eq hj,blockLosses,mul_sum]
  have maps (W) (hw : W ∈ q.marked J \ q.isolates J) : p W ∈ J ∩ q.ordinary :=
    mem_inter.mpr ⟨(mem_usable.mp (hp W hw).1).1,(hp W hw).2⟩
  rw [← sum_fiberwise_of_maps_to (g:=p) maps (fun W => q.loss (p W))]
  refine sum_le_sum fun U hu => ?_
  let F := (q.marked J \ q.isolates J).filter fun W => p W = U
  have sub : F ⊆ usable R.graph J U := by
    intro W hw
    obtain ⟨w,eq⟩ := mem_filter.mp hw
    rw [← eq]
    exact usable_symm (mem_filter.mp (mem_sdiff.mp w).1).1 (hp W w).1
  have lim := card_le_card sub
  rw [q.ordinary_degree (mem_filter.mp hj.1).1 (mem_inter.mp hu).1 (mem_inter.mp hu).2] at lim
  have eq : (∑ W ∈ F, q.loss (p W)) = ∑ _ ∈ F, q.loss U :=
    sum_congr rfl fun _ h => congrArg q.loss (mem_filter.mp h).2
  rw [sum_const,nsmul_eq_mul] at eq
  exact eq.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast lim)
    (q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)))

theorem end_credit (hx : x ∈ subtourLP n) (hj : q.relevant J) :
    0.03275*(∑ W ∈ q.marked J \ q.isolates J, (cutSum x W - 2)) ≤
      q.bridgeCreditAt J + q.endRemainder J := by
  rw [endRemainder]
  split
  next zero =>
    rw [bridgeCreditAt,ite_eq_left (show q.relevant J ∧ q.cycles J = 0 from ⟨hj,zero⟩),
      add_zero,mul_sum]
    have sub : q.marked J \ q.isolates J ⊆ J := sdiff_subset.trans (filter_subset _ _)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ hw _ =>
      q.unitVa_nn_at hx (q.blocks.sub _ (mem_filter.mp hj.1).1 hw)))
    refine sum_le_sum fun W hw => ?_
    have ho := (mem_filter.mp (mem_sdiff.mp hw).1).2.1
    have lim : cutSum x W - 2 ≤ 0.283 := (mem_filter.mp (mem_sdiff.mp ho).1).2.2.2.2.1.trans
      (by norm_num [Incidence.paperPolicy,Column.y])
    have nn := R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp hj.1).1 (sub hw)))
    unfold unitVa
    apply le_min <;> norm_num [Paths.Price.eps,Column.f] <;> linarith only [lim,nn]
  exact le_add_of_nonneg_left (q.bridgeCreditAt_nn hx hj.1)

theorem end_payment_net (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    0.038*q.endHeight J ≤ qE*q.hardLoss J + q.bridgeCreditAt J + q.endRemainder J := by
  choose! p hp using fun W (hw : W ∈ q.marked J \ q.isolates J) => end_first hw
  have bill := (q.ends_paid hx hq hj.1 (q.marked J \ q.isolates J) p
    (fun W hw => ⟨(mem_sdiff.mp hw).1,fun h => (mem_sdiff.mp hw).2
      (mem_filter.mpr ⟨q.mark_terminal_base J (mem_sdiff.mp hw).1,h⟩),hp W hw⟩)).1
  rw [← sum_div,← mul_sum,sum_add_distrib,← mul_sum] at bill
  have rate : (0.131:ℝ) ≤ qE := by
    norm_num [qE,Paths.Price.qE,Paths.Price.τ,Column.cQ,Column.zeta,Column.mu,Column.rho,
      Column.v,Column.B,Column.h,Column.fH,Column.theta,Column.R,Column.f]
  unfold endHeight
  linarith only [bill,end_loss hx hj p hp,end_credit hx hj,
    mul_le_mul_of_nonneg_right rate (q.hard_nn hx J)]

theorem end_height_cap (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J) :
    q.endHeight J ≤ 0.292*(((q.marked J \ q.isolates J).card):ℝ) := by
  have bound (W) (_ : W ∈ q.marked J \ q.isolates J) : q.height J W ≤ 0.292 :=
    (q.height_range hx hq hj.1 W).2.trans (by norm_num [Column.ell])
  have h := sum_le_sum bound
  unfold endHeight
  rwa [sum_const,nsmul_eq_mul,mul_comm] at h

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.end_payment_net
