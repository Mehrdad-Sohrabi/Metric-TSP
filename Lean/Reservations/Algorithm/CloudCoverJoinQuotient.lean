import CloudCoverJoinPins
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The deterministic signed join for comparisons two and three.
Each zero-mask row uses either a representative ordinary edge
or the value zero. The proof only computes a join on the original
graph. No solver for binary linear equations is assumed. -/
noncomputable section
namespace Reservations.Paper.SignedJoin.Layout
open Finset TSPGap DirectedLP Reservations.Parity
open scoped Classical symmDiff
set_option maxHeartbeats 1550000
set_option maxRecDepth 8100
variable {V E I J W : Type} [Fintype J] [Fintype V] [Fintype E] [Fintype I]
  [AddCommGroup W] [Module F W] {G : MGraph V E} {n k : ℕ}
  {B : Layout G n k} {A : List Item} {d : I → ℚ} {edge : E ↪ I} {r : I → W}

def quotientWeights (r : I → W) (S : Finset I) (a : J → W) (x : W →ₗ[F] F)
    (w : J → ℝ) (j : J) := if a j ∈ pins r S then 0 else maskedWeight a x w j

def Representatives (r : I → W) (S : Finset I) (a : J → W) (x : W →ₗ[F] F)
    (o : J → I) :=
  ∀ j, x (a j) = 0 → a j ∉ pins r S → r (o j) - a j ∈ pins r S

variable {S : Finset I} {a : J → W} {x : W →ₗ[F] F} {o : J → I}

theorem Representatives.exposed (ho : Representatives r S a x o) :
    Exposed r a x (pins r S).mkQ := by
  intro j hx hn
  have h : a j ∉ pins r S := fun hj => hn ((Submodule.Quotient.mk_eq_zero _).mpr hj)
  refine ⟨o j,sub_eq_zero.mp ?_⟩
  rw [← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (ho j hx h)

theorem Representatives.score_eq (ho : Representatives r S a x o)
    (w : J → ℝ) (y : W →ₗ[F] F) (hy : ∀ t ∈ pins r S, y t = 0) :
    score r (collect o (quotientWeights r S a x w)) y =
      ∑ j, maskedWeight a x w j * bit (y (a j)) := by
  unfold score
  rw [collect_sum o (quotientWeights r S a x w) (fun i => bit (y (r i)))]
  refine sum_congr rfl fun j _ => ?_
  by_cases hp : a j ∈ pins r S
  · simp [quotientWeights,hp,hy _ hp,bit]
  by_cases hx : x (a j) = 0
  · have h := hy _ (ho j hx hp)
    rw [map_sub,sub_eq_zero] at h
    simp [quotientWeights,hp,h]
  simp [quotientWeights,hp,maskedWeight,hx]

theorem select_quotient {solve : JoinSolver} (hs : Solves solve)
    (h : Lists A (B.item (fun e => d (edge e))))
    (hg : Cographic G edge r) (ho : Representatives r S a x o)
    (w : J → ℝ) (hd : ∀ i, (d i:ℝ) = pinnedWeights S
      (collect o (quotientWeights r S a x w)) i) :
    let X := B.picked (select solve (n,A))
    ∃ y : W →ₗ[F] F,
      (∀ e, y (r (edge e)) = 1 ↔ e ∈ X) ∧
      (∀ i, (∀ e, edge e ≠ i) → (y (r i) = 1 ↔ 0 < d i)) ∧
      (∀ t ∈ pins r S, y t = 0) ∧
      (∑ j, w j * maskPrice (x (a j)) ((pins r S).mkQ (a j))) ≤
        (score a w y + score a w (x+y))/2 := by
  obtain ⟨z,hz,cap⟩ := quotient_from_ordinary hg a x _ (generated_pins r S) ho.exposed w
  have pin (t) (ht : t ∈ pins r S) : z t = 0 :=
    hz t ((Submodule.Quotient.mk_eq_zero _).mpr ht)
  obtain ⟨y,hy,hf,hp,hv⟩ := select_pinned hs h hg z S (fun i hi => pin _ (pinned r S hi)) _ hd
  refine ⟨y,hy,hf,hp,cap.trans ?_⟩
  rw [ho.score_eq w z pin,ho.score_eq w y hp] at hv
  have diff := masked_difference a x w (fun j => bit (z (a j))) (fun j => bit (y (a j)))
  simp only [masked_identity,mul_div_assoc',mul_add,← sum_div,sum_add_distrib,
    mul_sub,sum_sub_distrib] at diff
  simp only [score,LinearMap.add_apply]
  linarith only [diff,hv]

end Reservations.Paper.SignedJoin.Layout
#print axioms Reservations.Paper.SignedJoin.Layout.select_quotient
