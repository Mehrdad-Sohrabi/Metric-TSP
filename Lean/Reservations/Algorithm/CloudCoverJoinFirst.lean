import CloudCoverJoinLinear
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The deterministic join output for a first comparison with given
mask and orientation. Only the signed coefficients are inputs to the
program. In particular the feasible benchmark need not be computed. -/
noncomputable section
namespace Reservations.Paper.SignedJoin.Layout
open Finset TSPGap DirectedLP Reservations.Parity
open scoped Classical symmDiff
set_option maxHeartbeats 1550000
set_option maxRecDepth 8100
variable {V E I J W : Type} [Fintype J] [Fintype V] [Fintype E] [Fintype I]
  [AddCommGroup W] [Module F W] {G : MGraph V E} {n k : ℕ}
  {B : Layout G n k} {A : List Item} {d : I → ℚ} {edge : E ↪ I} {r : I → W}

theorem selected_linear_price {solve : JoinSolver} (hs : Solves solve)
    (hA : Lists A (B.item (fun e => d (edge e))))
    (hg : Cographic G edge r) (p v : J → I) (x : W →ₗ[F] F)
    (w : I → ℝ) (m : J → ℝ) {b : I → ℝ} (hb : CutConstraints r b)
    (hd : ∀ i, (d i:ℝ) = maskedWeight r x w i +
      collect p (maskedWeight (marked r p v) x m) i -
      collect v (maskedWeight (marked r p v) x m) i) :
    let X := B.picked (select solve (n,A))
    ∃ y : W →ₗ[F] F,
      (∀ e, y (r (edge e)) = 1 ↔ e ∈ X) ∧
      (∀ i, (∀ e, edge e ≠ i) → (y (r i) = 1 ↔ 0 < d i)) ∧
      linearPrice r p v x w m b ≤
        linearPrice r p v x w m (fun i => bit (y (r i))) := by
  let d₀ := maskedWeight r x w
  let c := maskedWeight (marked r p v) x m
  let d' := fun i => d₀ i + collect p c i - collect v c i
  obtain ⟨y,read,free,hy⟩ := select_linear hs hA hg hb
  rw [show (∑ i, (d i:ℝ)*b i) = (∑ i, d' i*b i) from
    sum_congr rfl (fun i _ => congrArg (fun a => a*b i) (hd i))] at hy
  simp_rw [show ∀ i, (d i:ℝ) = d' i from hd] at hy
  let f := fun i => bit (y (r i))
  have h : (∑ i, d' i*b i) ≤ ∑ i, d' i*f i := by
    simpa only [f,bit,mul_ite,mul_one,mul_zero] using hy
  have hsum (g : I → ℝ) : (∑ i, d' i*g i) =
      (∑ i, d₀ i*g i) + ∑ j, c j*(g (p j)-g (v j)) := by
    simp only [d',sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,collect_sum,mul_sub]
    ring
  rw [hsum,hsum] at h
  refine ⟨y,read,free,?_⟩
  have h₁ := masked_difference r x w b f
  have h₂ := masked_difference (marked r p v) x m
    (fun j => b (p j)-b (v j)) (fun j => f (p j)-f (v j))
  rw [show (fun i => bit (y (r i))) = f from rfl]
  unfold linearPrice
  unfold d₀ c at h
  simp only [mul_sub,sum_sub_distrib] at h h₁ h₂
  linarith only [h,h₁,h₂]

theorem select_first {solve : JoinSolver} (hs : Solves solve)
    (hA : Lists A (B.item (fun e => d (edge e))))
    (hg : Cographic G edge r) (p v : J → I) (x : W →ₗ[F] F)
    (w : I → ℝ) (m : J → ℝ) (hm : ∀ j, 0 ≤ m j) {b : I → ℝ} (hb : CutConstraints r b)
    (hd : ∀ i, (d i:ℝ) = maskedWeight r x w i +
      collect p (maskedWeight (marked r p v) x m) i -
      collect v (maskedWeight (marked r p v) x m) i) :
    let X := B.picked (select solve (n,A))
    ∃ y : W →ₗ[F] F,
      (∀ e, y (r (edge e)) = 1 ↔ e ∈ X) ∧
      (∀ i, (∀ e, edge e ≠ i) → (y (r i) = 1 ↔ 0 < d i)) ∧
      linearPrice r p v x w m b ≤
        (score (augmented r p v) (Sum.elim w m) y +
         score (augmented r p v) (Sum.elim w m) (x+y))/2 := by
  obtain ⟨y,read,free,hy⟩ := selected_linear_price hs hA hg p v x w m hb hd
  refine ⟨y,read,free,hy.trans ?_⟩
  have hmark : (∑ j, m j*maskedValue (x (marked r p v j))
        (bit (y (r (p j)))-bit (y (r (v j))))) ≤
      ∑ j, m j*maskedValue (x (marked r p v j)) (bit (y (marked r p v j))) := by
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hm j)
    unfold maskedValue
    split
    · rw [marked,map_add]
      exact linearized _ _
    · exact le_rfl
  unfold linearPrice
  refine le_trans (add_le_add le_rfl hmark) ?_
  simp only [masked_identity,score,Fintype.sum_sum_type,augmented,Sum.elim_inl,Sum.elim_inr,
    LinearMap.add_apply,mul_div_assoc',mul_add,sum_add_distrib,← sum_div]
  exact le_of_eq (by ring)

end Reservations.Paper.SignedJoin.Layout
#print axioms Reservations.Paper.SignedJoin.Layout.select_first
