import Reservations.SpokeContacts
import Reservations.MarginGrid

/-!
# Truncated integral of the actual expensive-spoke estimate

Use the grid with one additional price y. The contact premium is
integrated up to the lesser of that price and the cheapest contact.
The correction for buying the pair is only charged above its own price.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1850000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T : Labels n} {i : Fin P.m} {A B V : Piece n}
    {y : ℝ} {G : Finset ℝ} {w : ℝ → ℝ}

theorem contact_min (ha : A ∈ (P.step i).ends) (hv : V ∈ (P.step i).rest)
    (hne : (P.contactEdges i A V).Nonempty) :
    ∃ e ∈ P.contactEdges i A V, P.contactCost i A V = c e ∧
      c e ∈ P.points ∧ P.price i ≤ c e ∧ c e < d.s ((P.site i).level+1) := by
  obtain ⟨e,he,le⟩ := exists_min_image (P.contactEdges i A V) c hne
  obtain ⟨ue,ef⟩ := mem_inter.mp he
  have hA := (P.site i).mem_children.mp ((P.avail i).sub (Region.Step.ends_sub (P.avail i) ha))
  refine ⟨e,he,least_eq he le,P.edge_point (mem_filter.mp ef).1,?_,(mem_filter.mp ef).2⟩
  exact hA.1.price (end_separate ha hv).2 ue

def contactPremium (P : Schedules d hx) (i : Fin P.m) (A V : Piece n) :=
  surcharge (P.price i) (P.contactCost i A V)

theorem contact_integral (ha : A ∈ (P.step i).ends)
    {S : Finset (Piece n)} (sub : S ⊆ (P.step i).rest)
    (hne : ∀ V ∈ S, (P.contactEdges i A V).Nonempty) (v : Piece n → ℝ)
    (hg : P.points ⊆ G)
    (hs : ∀ s ∈ G, (∑ t ∈ G, if t ≤ s then w t else 0) = d.compress s)
    (hy : y ∈ G) (hl : P.price i ≤ y) (hu : y < d.s ((P.site i).level+1)) :
    (∑ t ∈ G, (if P.price i < t ∧ t ≤ y then w t else 0) * P.expensive i A S v t) =
      P.adjustedUnit i * ∑ V ∈ S,
        min (surcharge (P.price i) y) (P.contactPremium i A V) * v V := by
  simp only [expensive,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro V hv
  obtain ⟨e,_,ea,eg,el,_⟩ := contact_min ha (sub hv) (hne V hv)
  have hmin : min y (c e) ∈ G :=
    (min_choice y (c e)).elim (fun h => h.symm ▸ hy) (fun h => h.symm ▸ hg eg)
  have m : min (surcharge (P.price i) y) (P.contactPremium i A V) =
      surcharge (P.price i) (min y (c e)) := by
    unfold contactPremium
    rw [ea]
    have h : 0 < P.price i := d.positive _
    rcases le_total y (c e) with a|a
    · rw [min_eq_left a,min_eq_left (surcharge_mono h a)]
    · rw [min_eq_right a,min_eq_right (surcharge_mono h a)]
  rw [m,← mul_assoc,← premium_length (le_min hl el) ((min_le_left _ _).trans_lt hu),
    ← d.layer_interval hs (hg (P.lower_point i)) hmin (le_min hl el),sum_mul]
  refine sum_congr rfl fun t _ => ?_
  simp only [ea,le_min_iff]
  split_ifs <;> simp only [zero_mul,mul_zero] <;> tauto

namespace Realized
variable (Q : Realized P T)

theorem spoke_credit (hc : IsMetric c) (hT : Greedy P.priorityKey T)
    (pair : P.Ends i A B) {S : Finset (Piece n)} (sub : S ⊆ (P.step i).rest)
    (hne : ∀ V ∈ S, (P.contactEdges i B V).Nonempty)
    (v : Piece n → ℝ) (weight : ∀ V ∈ S, v V ≤ (P.site i).link B V)
    (hl : P.price i ≤ y) (hu : y < d.s ((P.site i).level+1)) :
    P.adjustedUnit i * (∑ V ∈ S,
      min (surcharge (P.price i) y) (P.contactPremium i B V) * v V) ≤
      Q.balance i + P.adjustedUnit i * surcharge (P.price i) y * (0.367+componentFee P i) +
      P.adjustedUnit i * (ratio-Q.pairPrice i) * 1.37 := by
  let G := insert y P.points
  have hg : P.points ⊆ G := subset_insert _ _
  have hy : y ∈ G := mem_insert_self _ _
  obtain ⟨w,hw,_,hs⟩ := d.weights G (by
    intro t ht
    rcases mem_insert.mp ht with h|h
    · rw [h]
      exact (d.positive _).le.trans hl
    exact P.nonneg_points hc t h)
  have ha : c (Q.plan.a i) ∈ P.points :=
    P.edge_point (mem_filter.mpr ⟨mem_univ _,Q.plan.no_loop i (.inl rfl)⟩)
  obtain ⟨plo,phi⟩ := (Q.prices i).1
  have eq : d.compress (d.s ((P.site i).level+1))-d.compress (c (Q.plan.a i)) =
      P.adjustedUnit i*(ratio-Q.pairPrice i) := d.compress_tail plo phi
  rw [← contact_integral pair.mem.2 sub hne v hg hs hy hl hu,← Q.balance_on hg hs,
    ← premium_length hl hu,← d.layer_interval hs (hg (P.lower_point i)) hy hl,
    ← eq,← d.layer_interval hs (hg ha) (hg (P.upper_point i)) phi.le,
    sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  by_cases h : P.price i < t ∧ t ≤ y
  · have hu' := h.2.trans hu.le
    have hact : i ∈ P.active t := mem_filter.mpr ⟨mem_univ _,h.1,
      by simpa only [price,d.succ] using hu'⟩
    simp only [h,ite_true,hact,hu',and_true]
    have hh := mul_le_mul_of_nonneg_left (Q.spoke_weight hT pair sub v weight t) (hw t ht)
    unfold mateFee at hh
    split_ifs at hh ⊢ <;> linarith only [hh]
  rw [ite_eq_right h,zero_mul,zero_mul,add_zero]
  exact add_nonneg (mul_nonneg (hw _ ht) (ite_nonneg (Q.ψ_nonneg hT _ _) le_rfl))
    (mul_nonneg (ite_nonneg (hw _ ht) le_rfl) (by norm_num))

end Realized
end Reservations.Bands.Schedules
