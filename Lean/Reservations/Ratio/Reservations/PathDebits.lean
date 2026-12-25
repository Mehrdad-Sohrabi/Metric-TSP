import Reservations.PathPriority

/-! # The same two incidence allowances pay tested and untested edges -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable {T B : Labels q.final.card} {e : Label q.final.card} {i j : Fin q.final.card}

def creditPortion (T : Labels q.final.card) (J : Finset (Piece n)) (U V : Piece n) :=
  if V ∈ q.options T J U then min Incidence.paperPolicy.f (max 0 (q.testCredit U V)) else 0

def debitAt (T : Labels q.final.card) (J : Finset (Piece n)) (U V : Piece n) :=
  q.loss U + surcharge x V + q.creditPortion T J U V

theorem creditPortion_nn (T J U V) : 0 ≤ q.creditPortion T J U V :=
  ite_nonneg (le_min Incidence.paperPolicy.nonneg (le_max_left _ _)) le_rfl

theorem creditPortion_sum (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (T U) :
    (∑ V ∈ usable R.graph J U, q.creditPortion T J U V) ≤
      min Incidence.paperPolicy.f (q.prize T J U) := by
  rw [show (∑ V ∈ usable R.graph J U, q.creditPortion T J U V) =
      ∑ V ∈ q.options T J U, min Incidence.paperPolicy.f (max 0 (q.testCredit U V)) from
    by simp only [creditPortion,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr q.options_sub]]
  refine le_min ?_ (sum_le_sum fun _ _ => min_le_right _ _)
  by_cases hp : 0 < q.prize T J U
  · obtain ⟨V,hv,eq⟩ := q.positive_prize hx (mem_filter.mp hj).1 hp
    obtain ⟨_,ho,A,a,ta⟩ := q.options_mem.mp hv
    rw [sum_eq_single_of_mem V hv]
    · exact min_le_left _ _
    intro W hw hn
    obtain ⟨_,_,B,b,tb⟩ := q.options_mem.mp hw
    have hn' : q.testCredit U W ≤ 0 := le_of_not_gt fun h =>
      hn (q.single_credit hx (mem_filter.mp hj).1 ho a b ta tb (eq ▸ hp) h).symm
    rw [max_eq_left hn',min_eq_right Incidence.paperPolicy.nonneg]
  exact le_trans (sum_le_sum (s := q.options T J U) fun _ _ => min_le_right _ _)
    ((le_of_not_gt hp).trans Incidence.paperPolicy.nonneg)

theorem debitAt_nn (hx : x ∈ subtourLP n) (ho : U ∈ q.ordinary) (T J V) :
    0 ≤ q.debitAt T J U V :=
  add_nonneg (add_nonneg (q.loss_nn hx (q.ordinary_final ho)) (surcharge_nn _))
    (q.creditPortion_nn ..)

theorem extra_le (hj : J ∈ q.cyclic) (hu : U ∈ J) (ho : U ∈ q.ordinary) :
    (∑ V ∈ usable R.graph J U, surcharge x V) ≤ q.extra U := by
  have hs : usable R.graph J U ⊆ q.final.filter fun V => U ∈ q.sources V := by
    intro V hv
    obtain ⟨hb,hj⟩ := mem_filter.mp hj
    obtain ⟨hc,hl,_⟩ := mem_filter.mp ho
    exact mem_filter.mpr ⟨q.blocks.sub _ hb (mem_usable.mp hv).1,
      mem_filter.mpr ⟨hc,hl,J,hb,hj,hu,hv⟩⟩
  rw [extra,← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg hs fun V _ _ => surcharge_nn _

theorem debit_total (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) (T) :
    (∑ U ∈ J ∩ q.ordinary, ∑ V ∈ usable R.graph J U, q.debitAt T J U V) ≤
      2*q.blockLosses J + q.overcharge J + q.opportunities T J := by
  refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
  have sub : J ∩ q.ordinary ⊆ J := inter_subset_left
  have pos (U) : 0 ≤ min Incidence.paperPolicy.f (q.prize T J U) :=
    le_min Incidence.paperPolicy.nonneg (q.prize_nn ..)
  refine le_trans ?_ (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pos i))
  rw [blockLosses,overcharge,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U hu => ?_
  obtain ⟨hu,ho⟩ := mem_inter.mp hu
  unfold debitAt
  rw [sum_add_distrib,sum_add_distrib,sum_const,q.ordinary_degree (mem_filter.mp hj).1 hu ho,
    nsmul_eq_mul,Nat.cast_ofNat]
  exact add_le_add (add_le_add le_rfl (q.extra_le hj hu ho)) (q.creditPortion_sum hx hj T U)

theorem incident_face (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ∈ q.cyclic) (hu : U ∈ J) (ho : U ∈ q.ordinary) (hv : V ∈ usable R.graph J U)
    (T) : face x U V ≤ q.debitAt T J U V +
      (if V ∈ q.options T J U then 0 else Incidence.paperPolicy.f) := by
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  obtain ⟨hh,hl,_⟩ := mem_filter.mp ho
  obtain ⟨_,_,_,_,he,_⟩ := mem_filter.mp hh
  have g := (q.heavy hx hq (q.blocks.sub _ hj) hb hu (q.witness_neighbors hj hu ho)
    he hl hv).1
  have hs := surcharge_nn (x := x) V
  have ht := q.face_value (q.loss_nn hx (q.ordinary_final ho)) V
  have bound : face x U V ≤ q.loss U + surcharge x V + Incidence.paperPolicy.f := by
    unfold face
    rcases le_total 1 (pairSum x U V) with a|a
    · rw [min_eq_left a,sub_self]
      exact add_nonneg (add_nonneg (q.loss_nn hx (q.ordinary_final ho)) hs)
        Incidence.paperPolicy.nonneg
    rw [min_eq_right a]
    linarith only [g]
  rw [debitAt,creditPortion]
  split
  · rw [add_zero,add_min]
    exact le_min bound (by linarith only [ht,hs])
  rwa [add_zero]

end Reservations.Bands.Region.Schedule
