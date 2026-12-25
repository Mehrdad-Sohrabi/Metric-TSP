import Reservations.PairMargins
import Reservations.JointIntegral

/-!
# Site margins on a refined grid

The local surplus is independent of the set of threshold points,
provided that the two site boundaries and every edge price are included.
This permits a common refinement with the unchanged-cell correction.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T : Labels n} {w : ℝ → ℝ} {S : Finset ℝ}

def allBills (P : Schedules d hx) (i : Fin P.m) :=
  (edgeFinset n).filter fun e => P.stage e = i.val+1

theorem bills_filter (P : Schedules d hx) (i : Fin P.m) (t : ℝ) :
    P.billing t i = (P.allBills i).filter (fun e => c e < t) := by
  ext e
  simp only [billing,allBills,low,mem_filter]
  tauto

def difference (x : Vec n) (T : Labels n) (e : Label n) := (if e ∈ T then 1 else 0)-x e

theorem bought_difference (P : Schedules d hx) (T : Labels n) (i : Fin P.m) (t : ℝ) :
    ((P.bought T t i).card:ℝ) - (∑ e ∈ P.billing t i, x e) =
    ∑ e ∈ P.allBills i, if c e < t then difference x T e else 0 := by
  rw [← sum_filter,← bills_filter,bought]
  unfold difference
  rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,inter_comm,sum_const,nsmul_eq_mul,mul_one]

def surplusMass (P : Schedules d hx) (T : Labels n) (i : Fin P.m) :=
  ∑ e ∈ P.allBills i, (d.compress (d.s ((P.site i).level+1))-d.compress (c e))*difference x T e

theorem lower_point (P : Schedules d hx) (i : Fin P.m) : P.price i ∈ P.points :=
  mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem P.price (mem_univ i)))))

theorem upper_point (P : Schedules d hx) (i : Fin P.m) : d.s ((P.site i).level+1) ∈ P.points :=
  mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ i)))

theorem surplus_eq (T : Labels n) (sub : P.points ⊆ S)
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s) (i : Fin P.m) :
    (∑ t ∈ S, w t * (if i ∈ P.active t then
      ((P.bought T t i).card:ℝ)-(∑ e ∈ P.billing t i, x e) else 0)) =
      P.surplusMass T i := by
  have aux (t) :
      (if i ∈ P.active t then ((P.bought T t i).card:ℝ)-(∑ e ∈ P.billing t i, x e) else 0) =
      ∑ e ∈ P.allBills i, if c e < t ∧ t ≤ d.s ((P.site i).level+1) then difference x T e else 0 := by
    rw [P.bought_difference]
    simp only [active,mem_filter,mem_univ,true_and,price,← d.succ]
    split
    · rename_i a
      simp [a.2]
    · rename_i a
      refine (sum_eq_zero fun e he => ?_).symm
      have h := (d.band_eq.mp (P.stage_spec (mem_filter.mp he).2).1.1).1
      exact ite_eq_right fun ht => a ⟨h.trans_lt ht.1,ht.2⟩
  simp_rw [aux,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have hh := d.band_eq.mp (P.stage_spec (mem_filter.mp he).2).1.1
  rw [← d.layer_interval hs (sub (P.edge_point (mem_filter.mp he).1)) (sub (P.upper_point i))
    hh.2.le,sum_mul]
  exact sum_congr rfl fun t _ => by split <;> simp

namespace Realized
variable (Q : Realized P T)

def balance (i : Fin P.m) :=
  P.surplusMass T i + (Column.ds:ℝ)*P.price i*(P.excess i/2) + Q.debit i

theorem balance_on (sub : P.points ⊆ S)
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s) (i : Fin P.m) :
    (∑ t ∈ S, w t * (if i ∈ P.active t then Q.ψ t i else 0)) = Q.balance i := by
  have e : (∑ t ∈ S, w t * (if i ∈ P.active t then P.excess i/2 else 0)) =
      (Column.ds:ℝ)*P.price i*(P.excess i/2) := by
    have h := d.layer_interval hs (sub (P.lower_point i)) (sub (P.upper_point i))
      (show P.price i ≤ d.s ((P.site i).level+1) from d.monotone (by omega))
    unfold price at h
    rw [d.compress_width] at h
    unfold price
    rw [← h,sum_mul]
    refine sum_congr rfl fun t _ => ?_
    simp only [active,mem_filter,mem_univ,true_and,price,← d.succ]
    split <;> simp
  rw [balance,← surplus_eq T sub hs,← e,← Q.site_on sub hs,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold ψ
  split <;> ring

theorem margin_eq (L : Layers P) (i : Fin P.m) : Q.margin L i = Q.balance i :=
  Q.balance_on (Subset.refl _) L.sum_eq i

theorem balance_nonneg (hc : IsMetric c) (hT : Greedy P.priorityKey T) (i : Fin P.m) :
    0 ≤ Q.balance i := (Q.margin_eq (P.layers hc) i) ▸ Q.margin_nonneg _ hT i

end Realized
end Reservations.Bands.Schedules
