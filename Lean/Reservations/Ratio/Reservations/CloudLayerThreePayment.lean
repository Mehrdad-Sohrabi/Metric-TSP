import Reservations.CloudLayerThreeBase
import Reservations.CloudDensityPayment

/-!
# A density payment whenever one string is inactive

The general estimate charges three quarters of the coefficient per
unit of active rank. One inactive string suffices to fit this charge
even in rank two or three. When all strings are active and the rank
is three, the sharper short-step comparison works from five strings on.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.RimSelection
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Density Paths.Price Column
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T S : Labels q.final.card} {e : Label q.final.card}
  (L : q.RimSelection J T)

theorem payment_of_support (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T)
    {p : Vec q.final.card} {fee : ℝ} (hs : S ⊆ L.active)
    (b : Base L.active (rank L.base) p)
    (cost : 2*(f:ℝ)*((L.active.card:ℝ) - rank L.base L.active) ≤ fee +
      (w₀:ℝ)*pressure (rank L.base) L.activeD S +
      ∑ e ∈ L.active, Paths.Density.bill L.activeM L.activeX p e) :
    ∃ (C : q.CutPool J) (F : Labels q.final.card), Forest F (q.heavyPool J) ∧ L.base ∪ L.fixed ⊆ F ∧
      2*(f:ℝ)*q.cycles J ≤ fee +
        (w₀:ℝ)*(C.benefit + q.overcharge J) +
        (qE:ℝ)*(∑ e ∈ L.E, L.activeX e) +
        (w₀:ℝ)*(∑ e ∈ L.E, L.activeMiddle e) +
        ∑ e ∈ (L.E \ F) ∪ L.fixed, L.activeM e := by
  have ha := L.base_acyclic hj h t hk
  obtain ⟨C,hC⟩ := L.pressure_bound hx hj ha (hs.trans L.active_sub)
  have full := b.support L.base_edges L.base_disjoint L.active_sub
    ((L.pool_eq hj ha).trans (L.active_eq hj ha).symm)
  obtain ⟨F,hF,hk',paid⟩ := L.active_exchange hj h t hk full
  have ext : (∑ e ∈ L.active, Paths.Density.bill L.activeM L.activeX p e) =
      ∑ e ∈ L.E, Paths.Density.bill L.activeM L.activeX (onSupport L.active p) e := by
    apply Eq.trans _ (sum_subset L.active_sub (f:=Paths.Density.bill L.activeM L.activeX (onSupport L.active p)) ?_)
    · refine sum_congr rfl (fun e he => ?_)
      rw [Paths.Density.bill,Paths.Density.bill,onSupport,ite_eq_left he]
    intro e he no
    have off : e ∉ (q.circuit J).pool := fun hit => no (mem_inter.mpr ⟨he,hit⟩)
    rw [Paths.Density.bill,activeX,ite_eq_right off,onSupport,ite_eq_right no]
    ring
  refine ⟨C,F,hF,hk',?_⟩
  rw [L.active_eq hj ha,ext] at cost
  unfold Paths.Density.bill at cost
  rw [sum_add_distrib,← mul_sum] at cost
  linarith only [cost,paid,mul_le_mul_of_nonneg_left hC weight_limits.1]

theorem active_payment (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    ∃ (C : q.CutPool J) (F : Labels q.final.card), Forest F (q.heavyPool J) ∧ L.base ∪ L.fixed ⊆ F ∧
      2*(f:ℝ)*q.cycles J ≤ (3*(ae:ℝ)/4)*rank L.base L.active +
        (w₀:ℝ)*(C.benefit + q.overcharge J) +
        (qE:ℝ)*(∑ e ∈ L.E, L.activeX e) +
        (w₀:ℝ)*(∑ e ∈ L.E, L.activeMiddle e) +
        ∑ e ∈ (L.E \ F) ∪ L.fixed, L.activeM e := by
  have hf := (union_subset_union_right L.active_sub).trans L.base_edges
  have hd := L.base_disjoint.mono_right L.active_sub
  have nn : ∀ e ∈ L.active, 0 ≤ L.activeD e :=
    fun e he => L.activeD_nn hx hj e (L.active_sub he)
  have ch : Charges L.active L.activeD L.activeM L.activeX :=
    fun e he => L.active_charges hx hj e (L.active_sub he)
  obtain ⟨A,hs,_,hp⟩ := solid_max hf hd nn
  obtain ⟨p,b,cost⟩ := decomposition (graphic_bounds hf hd) le_rfl zero_le_one le_rfl ch
    (C:=3*(ae:ℝ)/4) (fun _ u _ => step u) hp
  have np : 0 ≤ pressure (rank L.base) L.activeD A := by
    simpa [pressure,rank] using hp ∅ (empty_subset L.active)
  have lim := mul_le_mul_of_nonneg_right (base_bound 0) np
  apply L.payment_of_support hx hj h t hk hs b
  linarith only [cost,lim]

theorem density_payment_three (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T)
    (ok : 4 ≤ rank L.base L.E ∨
      (rank L.base L.E = 3 ∧ 2 ≤ q.cycles J) ∨ ¬ L.E ⊆ (q.circuit J).pool) :
    ∃ (C : q.CutPool J) (F : Labels q.final.card), Forest F (q.heavyPool J) ∧ L.base ∪ L.fixed ⊆ F ∧
      2*(f:ℝ)*q.cycles J ≤ (ae:ℝ)*(rank L.base L.E-1) +
        (w₀:ℝ)*(C.benefit + q.overcharge J) +
        (qE:ℝ)*(∑ e ∈ L.E, L.activeX e) +
        (w₀:ℝ)*(∑ e ∈ L.E, L.activeMiddle e) +
        ∑ e ∈ (L.E \ F) ∪ L.fixed, L.activeM e := by
  have ha := L.base_acyclic hj h t hk
  by_cases all : L.E ⊆ (q.circuit J).pool
  · apply L.density_payment hx hj h t hk
    rcases ok with hr|⟨hr,hz⟩|no
    · exact .inl hr
    · have he := L.pool_eq hj ha
      have hz' : (2:ℝ) ≤ (q.cycles J:ℝ) := by exact_mod_cast hz
      apply L.large_three hj hr _ all
      have e : L.E.card = (q.strings J).card := card_image_of_injOn (L.pick_inj hj)
      rw [e] at he
      exact_mod_cast (show (5:ℝ) ≤ ((q.strings J).card:ℝ) by linarith only [he,hz',hr])
    exact (no all).elim
  obtain ⟨C,F,hF,keep,paid⟩ := L.active_payment hx hj h t hk
  refine ⟨C,F,hF,keep,?_⟩
  have h₁ := L.active_le hj ha all
  have h₂ := (graphic_bounds L.base_edges L.base_disjoint).floor L.active L.active_sub
  rw [zero_mul] at h₂
  have nn : 0 ≤ (ae:ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ ae)
  linarith only [paid,mul_le_mul_of_nonneg_left h₁ nn,mul_nonneg nn h₂]

end Reservations.Bands.Region.Schedule.RimSelection
#print axioms Reservations.Bands.Region.Schedule.RimSelection.active_payment
#print axioms Reservations.Bands.Region.Schedule.RimSelection.density_payment_three
