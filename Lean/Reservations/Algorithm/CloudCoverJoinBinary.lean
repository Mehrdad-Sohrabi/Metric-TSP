import CloudCoverJoinLinear
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Each binary functional satisfies every parity inequality.
This allows direct comparison of a deterministic signed join
against any other functional on the same ordinary rows. -/
noncomputable section
namespace Reservations.Paper.SignedJoin.Layout
open Finset TSPGap DirectedLP Reservations.Parity
open scoped Classical symmDiff
set_option maxHeartbeats 1550000
set_option maxRecDepth 8100
variable {V E I W : Type} [Fintype V] [Fintype E] [Fintype I]
  [AddCommGroup W] [Module F W] {G : MGraph V E} {n k : ℕ}
  {B : Layout G n k} {A : List Item} {d : I → ℚ} {edge : E ↪ I} {r : I → W}

omit [Fintype I] in
theorem binary_feasible (r : I → W) (z : W →ₗ[F] F) :
    CutConstraints r (fun i => bit (z (r i))) := by
  have box (i : I) : 0 ≤ bit (z (r i)) ∧ bit (z (r i)) ≤ 1 := by
    unfold bit
    split <;> simp
  refine ⟨box,?_⟩
  intro K hK P hP hodd
  have nn : ∀ i ∈ K \ P, 0 ≤ bit (z (r i)) := fun i _ => (box i).1
  have np : ∀ i ∈ P, 0 ≤ 1 - bit (z (r i)) := fun i _ => sub_nonneg.mpr (box i).2
  by_cases left : ∃ i ∈ K \ P, z (r i) = 1
  · obtain ⟨i,hi,h⟩ := left
    apply le_add_of_le_of_nonneg _ (sum_nonneg np)
    exact (show 1 ≤ bit (z (r i)) by simp [bit,h]).trans (single_le_sum nn hi)
  by_cases right : ∃ i ∈ P, z (r i) ≠ 1
  · obtain ⟨i,hi,h⟩ := right
    apply le_add_of_nonneg_of_le (sum_nonneg nn)
    exact (show 1 ≤ 1 - bit (z (r i)) by simp [bit,h]).trans (single_le_sum np hi)
  have h₁ : (∑ i ∈ K \ P, z (r i)) = 0 :=
    sum_eq_zero (fun i hi => (binary _).resolve_right (fun h => left ⟨i,hi,h⟩))
  have h₂ : (∑ i ∈ P, z (r i)) = (P.card : F) := by
    rw [sum_congr rfl (g := fun _ => (1 : F)) (fun i hi =>
      Classical.byContradiction fun h => right ⟨i,hi,h⟩)]
    simp
  have eq := sum_sdiff hP (f := fun i => z (r i))
  rw [h₁,h₂,zero_add,← map_sum,hK,map_zero] at eq
  have hd := (ZMod.natCast_eq_zero_iff _ 2).mp eq
  exact False.elim ((Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hd)) hodd)

theorem dominates {solve : JoinSolver} (hs : Solves solve)
    (h : Lists A (B.item (fun e => d (edge e))))
    (hg : Cographic G edge r) (z : W →ₗ[F] F) :
    let X := B.picked (select solve (n,A))
    ∃ y : W →ₗ[F] F,
      (∀ e, y (r (edge e)) = 1 ↔ e ∈ X) ∧
      (∀ i, (∀ e, edge e ≠ i) → (y (r i) = 1 ↔ 0 < d i)) ∧
      score r (fun i => (d i:ℝ)) z ≤ score r (fun i => (d i:ℝ)) y := by
  obtain ⟨y,hy,hf,hv⟩ := select_linear hs h hg (binary_feasible r z)
  refine ⟨y,hy,hf,?_⟩
  simpa only [score,bit,mul_ite,mul_one,mul_zero] using hv

end Reservations.Paper.SignedJoin.Layout
#print axioms Reservations.Paper.SignedJoin.Layout.dominates
