import Reservations.PathCycleInterior

/-! # Lower bound on mass inside the regions spanned by retained cycles -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

def innerRefund := ∑ J ∈ q.cyclic, (q.circuit J).surplus
def basisSizes := ∑ J ∈ q.cyclic, (q.circuit J).tree.card
def captured (J : Finset (Piece n)) :=
  2*∑ e ∈ q.portion q.liftLinks J, Incidence.mass x q.U e

theorem innerRefund_nn (hx : x ∈ subtourLP n) : 0 ≤ q.innerRefund :=
  sum_nonneg fun J _ => (q.circuit J).surplus_nn hx

theorem capture (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (q.circuit J).pressure + 2*((q.circuit J).tree.card:ℝ) + (q.circuit J).surplus ≤
    q.captured J + 3*q.hardLoss J + q.overcharge J := by
  let C := q.circuit J
  have hs : C.pool ⊆ q.cycleLinks := fun _ he => mem_biUnion.mpr ⟨_,hj,he⟩
  have ht : C.pool ⊆ q.portion q.liftLinks J := C.portion_sub hs q.cycleLinks_sub
  have h := C.terminal_bonds hx hq hj
  have hi := C.interior_bonds hx hj hs
  have hb : (∑ V ∈ q.terminals J, q.reception C.pool V) ≤
      ∑ V ∈ q.terminals J, q.reception (q.portion q.liftLinks J) V :=
    sum_le_sum fun V _ => q.reception_subset hx _ _ V fun _ _ he => q.indexed_mono ht he
  have he : q.captured J =
      (∑ U ∈ J ∩ q.ordinary, q.reception (q.portion q.liftLinks J) U) +
      ∑ U ∈ q.terminals J, q.reception (q.portion q.liftLinks J) U := by
    rw [captured,← q.reception_block (H := q.portion q.liftLinks J) (q.blocks.sub _ (mem_filter.mp hj).1) inter_subset_right,
      terminals,sum_inter_add_sum_sdiff]
  change 2*(C.interior.card:ℝ)+C.surplus ≤
    (∑ U ∈ J ∩ q.ordinary, q.reception (q.portion q.liftLinks J) U) + q.hardLoss J at hi
  change C.pressure + 2*(C.tree.card:ℝ) + C.surplus ≤ _
  rw [CycleSet.pressure]
  linarith only [h,hi,hb,he]

theorem capture_total (hx : x ∈ subtourLP n) (hq : q.Full) :
    q.cyclePrice + 2*q.basisSizes + q.innerRefund ≤
    2*(∑ e ∈ q.liftLinks, Incidence.mass x q.U e) + 3*q.QC + ∑ U ∈ q.final, q.heavyInc U := by
  rw [cyclePrice,basisSizes,Nat.cast_sum,mul_sum,innerRefund,← sum_add_distrib,← sum_add_distrib]
  refine (sum_le_sum fun _ hj => q.capture hx hq hj).trans ?_
  rw [← q.hard_total,← q.extra_total,← q.portion_sum q.liftLinks_sub,mul_sum,mul_sum,
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun J _ _ => ?_
  have h : 0 ≤ q.captured J := by
    rw [captured,← q.reception_block (H := q.portion q.liftLinks J) (q.blocks.sub _ ‹J ∈ q.blocks.blocks›) inter_subset_right]
    exact sum_nonneg fun _ _ => q.reception_nn hx ..
  exact add_nonneg (add_nonneg h (mul_nonneg (by norm_num) (q.hard_nn hx J)))
    (sum_nonneg fun _ _ => q.extra_nn _)

end Reservations.Bands.Region.Schedule
