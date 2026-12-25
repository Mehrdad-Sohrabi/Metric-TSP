import Reservations.SpokeAdvanceMatePoint
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! The member reserve is present over the whole band. For each
anchor its ordinary price protection holds on top of this reserve. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Mate
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Bands.Region.Schedule Bypass
open Bands
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {A B U V : Piece (n+1)} {t : ℝ} {e : Label (n+1)}
variable {pay : Fin L.m → ℝ} {F G : Labels (n+1)}


def reserveAt (L : d.Schedules hx) (i : Fin L.m) :=
  (Column.ds:ℝ) * L.price i * mateDifference x (L.step i)

theorem integrated (W : Realized L T) (hT : Greedy L.priorityKey T) (H : Layers L)
    (hi : farClass L i) {y M : ℝ} (hy : y ∈ L.points)
    (hl : L.price i ≤ y) (hh : y < d.s ((L.site i).level+1))
    (bound : ∀ t, L.price i < t → t ≤ y → mateDifference x (L.step i) + M ≤ W.ψ t i) :
    reserveAt L i + L.adjustedUnit i * surcharge (L.price i) y * M ≤ W.balance i := by
  have width := d.layer_interval H.sum_eq (L.lower_point i) (L.upper_point i)
    (show L.price i ≤ d.s ((L.site i).level+1) from d.monotone (by omega))
  unfold Bands.Schedules.price at width
  rw [d.compress_width] at width
  have f : reserveAt L i =
      ∑ t ∈ L.points, (if i ∈ L.active t then H.w t else 0) * mateDifference x (L.step i) := by
    rw [←sum_mul]
    unfold reserveAt
    simp only [Bands.Schedules.active,mem_filter,mem_univ,true_and,Bands.Schedules.price,←d.succ]
    exact congrArg (fun z => z * mateDifference x (L.step i)) width.symm
  rw [f,←premium_length hl hh,←d.layer_interval H.sum_eq (L.lower_point i) hy hl,
    sum_mul,←sum_add_distrib,←W.margin_eq H]
  refine sum_le_sum fun t ht => ?_
  by_cases on : L.price i < t ∧ t ≤ y
  · have h : i ∈ L.active t := mem_filter.mpr ⟨mem_univ _,on.1,
      by simpa only [Bands.Schedules.price,d.succ] using on.2.trans hh.le⟩
    rw [ite_eq_left on,ite_eq_left h,ite_eq_left h,←mul_add]
    exact mul_le_mul_of_nonneg_left (bound _ on.1 on.2) (H.positive _ ht)
  rw [ite_eq_right on,zero_mul,add_zero]
  by_cases h : i ∈ L.active t
  · rw [ite_eq_left h,ite_eq_left h]
    exact mul_le_mul_of_nonneg_left (all_layers W hT hi t) (H.positive _ ht)
  rw [ite_eq_right h,ite_eq_right h,zero_mul,mul_zero]

theorem high_contact (W : Realized L T) (hc : IsMetric c) (hT : Greedy L.priorityKey T)
    (hi : farClass L i) (ha : U ∈ (L.step i).ends)
    (hd : F ⊆ betweenEdges U (L.C i)) (he : e ∈ F) (le : ∀ f ∈ F, c e ≤ c f)
    (hh : c e < d.s ((L.site i).level+1)) (mass : 0.65 ≤ ∑ f ∈ F, x f) :
    reserveAt L i + L.adjustedUnit i * min (W.pairPrice i) (surcharge (L.price i) (c e)) *
      0.65 ≤ W.balance i := by
  have he' : e ∈ edgeFinset (n+1) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp (hd he)).2
    exact mem_filter.mpr ⟨mem_univ _, fun h =>
      disjoint_left.mp ((L.primary i).away ha) hu ((Sym2.mk_isDiag_iff.mp h).symm ▸ hv)⟩
  have hA := (L.site i).mem_children.mp ((L.avail i).sub (Region.Step.ends_sub (L.avail i) ha))
  have hl : L.price i ≤ c e := hA.1.price ((L.primary i).away ha) (hd he)
  have h₁ : c (W.plan.a i) ∈ L.points :=
    L.edge_point (mem_filter.mpr ⟨mem_univ _,W.plan.no_loop i (.inl rfl)⟩)
  have h₂ := L.edge_point he'
  let y := min (c (W.plan.a i)) (c e)
  have hm : y ∈ L.points := by
    unfold y
    rcases min_choice (c (W.plan.a i)) (c e) with a|a
    · exact a.symm ▸ h₁
    exact a.symm ▸ h₂
  have k : L.price i ≤ y := le_min (W.prices i).1.1 hl
  have r : y < d.s ((L.site i).level+1) := (min_le_right _ _).trans_lt hh
  have m : min (W.pairPrice i) (surcharge (L.price i) (c e)) = surcharge (L.price i) y := by
    unfold y Realized.pairPrice
    have h : 0 < L.price i := d.positive _
    rcases le_total (c (W.plan.a i)) (c e) with a|a
    · rw [min_eq_left a,min_eq_left (surcharge_mono h a)]
    · rw [min_eq_right a,min_eq_right (surcharge_mono h a)]
  rw [m]
  refine integrated W hT (L.layers hc) hi hm k r ?_
  intro t _ ht
  have g : t ≤ c (W.plan.a i) := ht.trans (min_le_left _ _)
  have z : ∀ f ∈ F, t ≤ c f := fun f hf => ht.trans ((min_le_right _ _).trans (le f hf))
  rw [Region.Step.ends,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · simpa only [sum_empty,add_zero,min_eq_left mass] using
      costly_pair W hT hi g hd (empty_subset _) z (by simp)
  simpa only [sum_empty,zero_add,min_eq_left mass] using
    costly_pair W hT hi g (empty_subset _) hd (by simp) z

theorem anchor (hc : IsMetric c) (hT : Greedy L.priorityKey T)
    (pr : Charge W pay i) (ha : U ∈ (L.step i).ends)
    (X : L.Anchor i U (anchorMass L i)) :
    reserveAt L i + L.adjustedUnit i * L.contactPremium i U X.A * 0.65 ≤ W.balance i := by
  have mass : 0.65 ≤ (L.site i).link U X.A :=
    (by norm_num : (0.65:ℝ) ≤ 0.68).trans ((mass_bound L i).trans X.heavy)
  have fx := L.final_rest (mem_filter.mp X.final).2
  have nonempty : (L.contactEdges i U X.A).Nonempty := by
    by_contra! h
    rw [← contact_mass ha fx,h,sum_empty] at mass
    norm_num at mass
  obtain ⟨e,he,hcst,_,_,eup⟩ := contact_min ha fx nonempty
  have hp := (direct_off L pr.far.1.2.1).1
  have narrow : L.contactEdges i U X.A ⊆ betweenEdges U (L.C i) :=
    (contact_billed ha fx).trans (principal_bills hp ha)
  have minimal : ∀ f ∈ L.contactEdges i U X.A, c e ≤ c f := by
    intro f hf
    rw [← hcst]
    exact least_le hf
  have cap := high_contact W hc hT pr.far ha narrow he minimal eup
    ((contact_mass ha fx).symm ▸ mass)
  have old := anchor_credit hc hT pr ha X
  have le : L.contactPremium i U X.A ≤ W.pairPrice i := by
    apply le_of_mul_le_mul_left _ (L.adjustedUnit_pos i)
    have fl : L.price i ≤ L.adjustedUnit i := Windows.floor_ge d _
    have ge := mul_le_mul_of_nonneg_left pr.high (L.adjustedUnit_pos i).le
    linarith only [ge,old,pr.small,fl,sitePrice_nonneg L i]
  unfold contactPremium at le ⊢
  rw [hcst] at le ⊢
  rwa [min_eq_right le] at cap

end Reservations.Assembly.Discount.Cutoff.Mate
#print axioms Reservations.Assembly.Discount.Cutoff.Mate.anchor
