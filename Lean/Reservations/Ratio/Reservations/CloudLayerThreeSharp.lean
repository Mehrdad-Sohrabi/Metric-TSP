import Reservations.CloudLayerThreePayment

/-!
# A uniform coefficient for every density

The two quadratic tests both hold with the same coefficient 0.093.
Hence the four-cycle, like every other rank-three component, fits
the comparison with 2 ae. No lower bound on the cycle count is needed.
-/
noncomputable section
namespace Reservations.Paths.Density
open Column Price
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem sharp_tests :
    2*f*f/(1-f) ≤ 0.093 ∧ (max 0 (D₁-1.5*0.093))^2 ≤ 4*B₁ ∧
    (max 0 (D₂-2*0.093))^2 ≤ 4*B₂ ∧ 0.093*3 ≤ 2*ae := by decide +kernel

private theorem quadratic (d b t : ℝ) (ht : 0 ≤ t) (h : max 0 d ^ 2 ≤ 4*b) :
    d*t - b - t^2 ≤ 0 := by
  have u := mul_le_mul_of_nonneg_right (le_max_right 0 d) ht
  linarith only [u,h,sq_nonneg (max 0 d - 2*t)]

theorem sharp_step {t : ℝ} (ht : 0 ≤ t) :
    2*(f:ℝ)*(1-t) - weight t * (2*(1-(f:ℝ))-2*t) ≤ 0.093*t := by
  unfold weight
  rcases min_choice ((f:ℝ)/(1-f)) (min ((1+(qE:ℝ)-t)/3) ((1+2*(qE:ℝ)-t)/4)) with h|h
  · rw [h]
    have hn : 1-(f:ℝ) ≠ 0 := by exact_mod_cast (by decide +kernel : 1-f ≠ 0)
    have h₃ : 2*(f:ℝ)*f/(1-f) ≤ 0.093 := by
      have a := (Rat.cast_le (K:=ℝ)).mpr sharp_tests.1
      push_cast at a
      norm_num at a ⊢
      exact a
    calc
      _ = 2*(f:ℝ)*f/(1-f)*t := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₃ ht
  rw [h]
  rcases min_choice ((1+(qE:ℝ)-t)/3) ((1+2*(qE:ℝ)-t)/4) with e|e
  · rw [e]
    have h₁ : ((D₁:ℝ)-1.5*0.093)*t-B₁-t^2 ≤ 0 := quadratic _ _ _ ht (by
      have a := (Rat.cast_le (K:=ℝ)).mpr sharp_tests.2.1
      rw [sq] at a ⊢
      push_cast at a
      norm_num at a ⊢
      exact a)
    unfold D₁ B₁ at h₁
    push_cast at h₁
    linarith only [h₁]
  rw [e]
  have h₂ : ((D₂:ℝ)-2*0.093)*t-B₂-t^2 ≤ 0 := quadratic _ _ _ ht (by
    have a := (Rat.cast_le (K:=ℝ)).mpr sharp_tests.2.2.1
    rw [sq] at a ⊢
    push_cast at a
    norm_num at a ⊢
    exact a)
  unfold D₂ B₂ at h₂
  push_cast at h₂
  linarith only [h₂]

theorem sharp_three {r : ℝ} (hr : 3 ≤ r) : 0.093*r ≤ (ae:ℝ)*(r-1) := by
  have h : 0.093*3 ≤ 2*(ae:ℝ) := by
    have a := (Rat.cast_le (K:=ℝ)).mpr sharp_tests.2.2.2
    push_cast at a
    norm_num at a ⊢
    exact a
  linarith only [h,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hr),hr]

end Reservations.Paths.Density

namespace Reservations.Bands.Region.Schedule.RimSelection
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Density Paths.Price Column
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T : Labels q.final.card}
  (L : q.RimSelection J T)
theorem sharp_active_payment (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    ∃ (C : q.CutPool J) (F : Labels q.final.card), Forest F (q.heavyPool J) ∧ L.base ∪ L.fixed ⊆ F ∧
      2*(f:ℝ)*q.cycles J ≤ 0.093*rank L.base L.active +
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
    (C:=0.093) (fun _ u _ => sharp_step u) hp
  have np : 0 ≤ pressure (rank L.base) L.activeD A := by
    simpa [pressure,rank] using hp ∅ (empty_subset L.active)
  have lim := mul_le_mul_of_nonneg_right (base_bound 0) np
  apply L.payment_of_support hx hj h t hk hs b
  linarith only [cost,lim]

theorem rank_three_payment (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (hr : 3 ≤ rank L.base L.E) :
    ∃ (C : q.CutPool J) (F : Labels q.final.card), Forest F (q.heavyPool J) ∧ L.base ∪ L.fixed ⊆ F ∧
      2*(f:ℝ)*q.cycles J ≤ (ae:ℝ)*(rank L.base L.E-1) +
        (w₀:ℝ)*(C.benefit + q.overcharge J) +
        (qE:ℝ)*(∑ e ∈ L.E, L.activeX e) +
        (w₀:ℝ)*(∑ e ∈ L.E, L.activeMiddle e) +
        ∑ e ∈ (L.E \ F) ∪ L.fixed, L.activeM e := by
  obtain ⟨C,F,hF,keep,paid⟩ := L.sharp_active_payment hx hj h t hk
  refine ⟨C,F,hF,keep,?_⟩
  have split := L.rank_split hj (L.base_acyclic hj h t hk)
  linarith only [paid,sharp_three hr,split,Nat.cast_nonneg (α:=ℝ) (L.E \ L.active).card]

end Reservations.Bands.Region.Schedule.RimSelection
#print axioms Reservations.Paths.Density.sharp_step
#print axioms Reservations.Bands.Region.Schedule.RimSelection.sharp_active_payment
#print axioms Reservations.Bands.Region.Schedule.RimSelection.rank_three_payment
