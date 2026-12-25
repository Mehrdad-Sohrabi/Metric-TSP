import Reservations.PrincipalBonus

/-!
# A concrete extra saving for primary contacts
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T : Labels n} {i : Fin P.m} {A B : Piece n}
    {e : Label n} {t : ℝ}

def adjustedUnit (P : Schedules d hx) (i : Fin P.m) := (1+(Column.u:ℝ))*P.price i

theorem adjustedUnit_pos (P : Schedules d hx) (i : Fin P.m) : 0 < P.adjustedUnit i :=
  mul_pos (by norm_num [Column.u]) (d.positive _)

theorem premium_length {y : ℝ} (hl : P.price i ≤ y)
    (hh : y < d.s ((P.site i).level+1)) :
    d.compress y-d.compress (P.price i) = P.adjustedUnit i * surcharge (P.price i) y := by
  have a := d.compress_tail (i:=(P.site i).level) hl hh
  have b := d.compress_width (P.site i).level
  have h : (1+(Column.u:ℝ))*ratio = (Column.ds:ℝ) := by
    rw [ratio,mul_div_cancel₀ _ (by norm_num [Column.u])]
  unfold adjustedUnit price
  linarith only [a,b,congrArg (fun q => q*d.s (P.site i).level) h]

theorem surcharge_mono {a b k : ℝ} (hk : 0 < k) (h : a ≤ b) :
    surcharge k a ≤ surcharge k b :=
  div_le_div_of_nonneg_right (max_le_max le_rfl
    (sub_le_sub_right (sub_le_sub_right (div_le_div_of_nonneg_right h hk.le) _) _))
      (by norm_num [Column.u])

theorem surcharge_nn (k a : ℝ) : 0 ≤ surcharge k a :=
  div_nonneg (le_max_left _ _) (by norm_num [Column.u])

namespace Realized
variable (Q : Realized P T)

theorem linear_margin (hT : Greedy P.priorityKey T) (L : Layers P) {y M : ℝ}
    (hy : y ∈ P.points) (hl : P.price i ≤ y) (hh : y < d.s ((P.site i).level+1))
    (h : ∀ t, P.price i < t → t ≤ y → M ≤ Q.ψ t i) :
    P.adjustedUnit i * surcharge (P.price i) y * M ≤ Q.margin L i := by
  have h0 : P.price i ∈ P.points :=
    mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem P.price (mem_univ i)))))
  rw [← premium_length hl hh,← d.layer_interval L.sum_eq h0 hy hl,sum_mul]
  apply sum_le_sum
  intro t ht
  split
  · rename_i a
    have hs : i ∈ P.active t := mem_filter.mpr ⟨mem_univ _,a.1,
      by simpa only [price,d.succ] using a.2.trans hh.le⟩
    rw [ite_eq_left hs]
    exact mul_le_mul_of_nonneg_left (h _ a.1 a.2) (L.positive _ ht)
  · rw [zero_mul]
    exact mul_nonneg (L.positive _ ht) (ite_nonneg (Q.ψ_nonneg hT _ _) le_rfl)

theorem principal_credit (hT : Greedy P.priorityKey T) (L : Layers P)
    (hp : P.Principal i) (ha : A ∈ (P.step i).ends)
    {D : Labels n} (hd : D ⊆ betweenEdges A (P.C i))
    (he : e ∈ D) (le : ∀ f ∈ D, c e ≤ c f)
    (hh : c e < d.s ((P.site i).level+1)) :
    P.adjustedUnit i * min (Q.pairPrice i) (surcharge (P.price i) (c e)) *
      min 1 (∑ f ∈ D, x f) ≤ Q.margin L i := by
  have he' : e ∈ edgeFinset n := by
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp (hd he)).2
    exact mem_filter.mpr ⟨mem_univ _, fun h =>
      disjoint_left.mp ((P.primary i).away ha) hu ((Sym2.mk_isDiag_iff.mp h).symm ▸ hv)⟩
  have hA := (P.site i).mem_children.mp ((P.avail i).sub (Region.Step.ends_sub (P.avail i) ha))
  have hl : P.price i ≤ c e := hA.1.price ((P.primary i).away ha) (hd he)
  have h₁ : c (Q.plan.a i) ∈ P.points :=
    P.edge_point (mem_filter.mpr ⟨mem_univ _,Q.plan.no_loop i (.inl rfl)⟩)
  have h₂ := P.edge_point he'
  let y := min (c (Q.plan.a i)) (c e)
  have hm : y ∈ P.points := by
    unfold y
    rcases min_choice (c (Q.plan.a i)) (c e) with h|h
    · exact h.symm ▸ h₁
    · exact h.symm ▸ h₂
  have k : P.price i ≤ y := le_min (Q.prices i).1.1 hl
  have r : y < d.s ((P.site i).level+1) := (min_le_right _ _).trans_lt hh
  have m : min (Q.pairPrice i) (surcharge (P.price i) (c e)) = surcharge (P.price i) y := by
    unfold y pairPrice
    have h : 0 < P.price i := d.positive _
    rcases le_total (c (Q.plan.a i)) (c e) with a|a
    · rw [min_eq_left a,min_eq_left (surcharge_mono h a)]
    · rw [min_eq_right a,min_eq_right (surcharge_mono h a)]
  rw [m]
  refine Q.linear_margin hT L hm k r ?_
  intro t _ ht
  have g : t ≤ c (Q.plan.a i) := ht.trans (min_le_left _ _)
  have z : ∀ f ∈ D, t ≤ c f := fun f hf => ht.trans ((min_le_right _ _).trans (le f hf))
  rw [Region.Step.ends,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · simpa using Q.primary_margin hT hp g hd (empty_subset _) z (by simp)
  · simpa using Q.primary_margin hT hp g (empty_subset _) hd (by simp) z

end Realized
end Reservations.Bands.Schedules
