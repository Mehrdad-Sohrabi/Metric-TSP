import Reservations.ClearThreshold

noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T : Labels n} {t : ℝ} {w : ℝ → ℝ}

theorem lost_on (P : Schedules d hx) {S : Finset ℝ} (sub : P.points ⊆ S) (hs : ∀ s ∈ S,
    (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s) :
    (∑ t ∈ S, w t * ∑ _i ∈ P.active t, 2*(Column.hp:ℝ)) =
    2*(Column.hp:ℝ)*(Column.ds:ℝ)*(∑ i, P.price i) := by
  simp only [active,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hl : d.s (P.site i).level ∈ S :=
    sub <| mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem P.price (mem_univ i)))))
  have hr : d.s ((P.site i).level+1) ∈ S :=
    sub <| mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ i)))
  have he := d.layer_interval hs hl hr (d.monotone (by omega))
  simp only [mul_ite,mul_zero,price,← d.succ]
  rw [d.compress_width] at he
  rw [mul_assoc,← he,mul_sum]
  apply sum_congr rfl
  intro t _
  split <;> ring

namespace Realized
variable (Q : Realized P T)

theorem site_on {S : Finset ℝ} (sub : P.points ⊆ S) (hs : ∀ s ∈ S,
    (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s) (i : Fin P.m) :
    (∑ t ∈ S, w t * (if i ∈ P.active t then Q.charge t i else 0)) = Q.debit i := by
  obtain ⟨ha,hb,hp⟩ := Q.prices i
  have hl : d.s (P.site i).level ∈ S :=
    sub <| mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem P.price (mem_univ i)))))
  have hr : d.s ((P.site i).level+1) ∈ S :=
    sub <| mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ i)))
  have hA : c (Q.plan.a i) ∈ S :=
    sub <| P.edge_point (mem_filter.mpr ⟨mem_univ _,Q.plan.no_loop i (.inl rfl)⟩)
  have hB : c (Q.plan.b i) ∈ S :=
    sub <| P.edge_point (mem_filter.mpr ⟨mem_univ _,Q.plan.no_loop i (.inr (.inl rfl))⟩)
  have hP : c (Q.plan.alt i) ∈ S :=
    sub <| P.edge_point (mem_filter.mpr ⟨mem_univ _,Q.plan.no_loop i (.inr (.inr rfl))⟩)
  simp only [active,mem_filter,mem_univ,true_and,price,← d.succ,charge]
  rw [d.layer_charge hs _ _ hl hr hA hB hP (d.positive _).le
    ⟨ha.1,ha.2.le⟩ ⟨hb.1,hb.2.le⟩ ⟨hp.1,hp.2.le⟩,
    d.compress_width,d.compress_min ha.1 ha.2 hb.1 hb.2,d.compress_edge hp.1 hp.2,
    sub_sub_sub_cancel_right,d.compress_tail ha.1 ha.2]
  unfold debit pairPrice extra price
  ring

end Realized
end Reservations.Bands.Schedules
