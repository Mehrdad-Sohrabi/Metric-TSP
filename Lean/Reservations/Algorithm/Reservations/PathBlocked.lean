import Reservations.PathBypassPaid
import Reservations.PathIncrements

/-! # Allocation of credit between incoming parities -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Route RecursiveTSP.Pricing Paths.Search
variable {e : Label q.final.card} {l : Label q.final.card → Label n} {A : Piece n}
  {ok : Piece n → Prop} {w : Vec n} {G : Edges n}

def extra (U : Piece n) := ∑ V ∈ q.final, if U ∈ q.sources V then surcharge x V else 0

theorem extra_nn (U) : 0 ≤ q.extra U :=
  sum_nonneg fun _ _ => ite_nonneg (surcharge_nn _) le_rfl

theorem extra_sum : ∑ U ∈ q.ordinary, q.extra U = ∑ V ∈ q.final, q.heavyInc V := by
  unfold extra heavyInc
  rw [sum_comm]
  apply sum_congr rfl
  intro V _
  rw [← sum_filter,inter_comm]
  congr 1

theorem prize_le (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hp : 0 < q.prize H J U) :
    U ∈ q.ordinary ∧ q.prize H J U ≤ Incidence.paperPolicy.f + q.extra U := by
  obtain ⟨V,hv,eq⟩ := q.positive_prize hx (mem_filter.mp hj).1 hp
  obtain ⟨hvJ,ho,_,a,_⟩ := q.options_mem.mp hv
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  obtain ⟨hh,hl,_⟩ := mem_filter.mp ho
  obtain ⟨_,_,_,_,he,_⟩ := mem_filter.mp hh
  have m := (q.heavy hx hq (q.blocks.sub J hj) hb a.inside
    (q.witness_neighbors hj a.inside ho) he hl (q.options_sub hv)).1
  have hs : U ∈ q.sources V :=
    mem_filter.mpr ⟨hh,hl,J,hj,hb,a.inside,q.options_sub hv⟩
  have upper : surcharge x V ≤ q.extra U := by
    have h := single_le_sum (f := fun W => if U ∈ q.sources W then surcharge x W else 0)
      (fun W _ => ite_nonneg (surcharge_nn W) le_rfl) (q.blocks.sub _ hj hvJ)
    rw [ite_eq_left hs] at h
    exact h
  refine ⟨ho,?_⟩
  rw [eq,testCredit]
  linarith only [m,upper]

def blocked (H : Labels q.final.card) (J : Finset (Piece n)) (G : Edges n) :=
  J.filter fun U => ¬Even (crossings U G) ∧ 0 < q.prize H J U

def eligibleSum (H : Labels q.final.card) (J : Finset (Piece n)) (G : Edges n) :=
  ∑ U ∈ J, if Even (crossings U G) then q.prize H J U else 0

def overcharge (J : Finset (Piece n)) := ∑ U ∈ J ∩ q.ordinary, q.extra U

def opportunities (H : Labels q.final.card) (J : Finset (Piece n)) :=
  max ((∑ U ∈ J, q.prize H J U) - q.overcharge J)
    (∑ U ∈ J, min Incidence.paperPolicy.f (q.prize H J U))

theorem blocked_sub (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) (G H) :
    q.blocked H J G ⊆ J ∩ q.ordinary := fun _ hu =>
  mem_inter.mpr ⟨(mem_filter.mp hu).1,(q.prize_le hx hq hj (mem_filter.mp hu).2.2).1⟩

theorem block_credit (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) (G H) :
    q.opportunities H J ≤ q.eligibleSum H J G +
      (q.blocked H J G).card*Incidence.paperPolicy.f := by
  have split : ∑ U ∈ J, q.prize H J U =
      q.eligibleSum H J G + ∑ U ∈ q.blocked H J G, q.prize H J U := by
    rw [eligibleSum,blocked,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro U _
    by_cases h : Even (crossings U G)
    · simp [h]
    by_cases hp : 0 < q.prize H J U
    · simp [h,hp]
    simp [le_antisymm (le_of_not_gt hp) (q.prize_nn H J U)]
  have ht := sum_le_sum (s := q.blocked H J G)
    (fun U hu => (q.prize_le hx hq hj (mem_filter.mp hu).2.2).2)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at ht
  have hi : ∑ U ∈ q.blocked H J G, q.extra U ≤ q.overcharge J :=
    sum_le_sum_of_subset_of_nonneg (q.blocked_sub hx hq hj G H) (fun _ _ _ => q.extra_nn _)
  rw [opportunities,split,max_le_iff]
  refine ⟨by linarith only [ht,hi],?_⟩
  rw [eligibleSum,← nsmul_eq_mul,← sum_const,blocked,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun U hu => ?_
  by_cases h : Even (crossings U G)
  · simp [h]
  by_cases hp : 0 < q.prize H J U
  · simp [h,hp]
  simp only [h,hp,not_false_eq_true,true_and,↓reduceIte,add_zero]
  exact (min_le_right _ _).trans (le_of_not_gt hp)

theorem eligible_nn (H J G) : 0 ≤ q.eligibleSum H J G :=
  sum_nonneg fun U _ => ite_nonneg (q.prize_nn H J U) le_rfl

theorem enough_even (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (tree : q.OnTree H J l) (hw : Tariff R w) (G : Edges n) :
    ∃ z : Kit n, q.BlockKit J G z ∧
      3*Charge w c x z + R.price*q.eligibleSum H J G ≤ 3 * ∑ e ∈ H, w (l e) := by
  obtain ⟨a⟩ := q.choose_system H J hx hj tree.forest (fun U => Even (crossings U G))
  obtain ⟨z⟩ := a.release tree
  refine ⟨_,z.valid tree hj (fun U hu => (a.eligible U hu).2),?_⟩
  have h : q.eligibleSum H J G ≤ 3*a.credit := by
    refine le_trans ?_ a.ordered
    exact le_of_eq (sum_congr rfl (fun U _ => by split <;> simp_all only))
  have hs : 0 ≤ R.price := (d.positive R.level).le
  linarith only [z.paid tree hw.high,mul_le_mul_of_nonneg_left h hs]

end Reservations.Bands.Region.Schedule
