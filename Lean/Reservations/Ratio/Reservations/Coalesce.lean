import Reservations.Means

/-!
# Coalescing prices of repeated ordinary rows

Two occurrences with equal binary rows must receive the same cut-feasible
price. Their real coefficients can therefore be collected before choosing
donor panels. In particular a repeated row cannot be forced to receive two
different signs by opposite coefficients on its occurrences.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset TSPGap Parity
open scoped Classical
set_option maxHeartbeats 700000

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

theorem repeated_le {p : I → ℝ} (h : CutConstraints D.raw p) {i k : I}
    (eq : D.raw i = D.raw k) : p i ≤ p k := by
  by_cases ne : i = k
  · rw [ne]
  have dep : ∑ u ∈ ({i,k} : Finset I), D.raw u = 0 := by rw [sum_pair ne,eq,double_zero]
  have hh := h.2 {i,k} dep {i} (by simp) (by simp)
  have sd : ({i,k} : Finset I) \ {i} = {k} := by ext x; simp; grind
  rw [sd,sum_singleton,sum_singleton] at hh
  linarith

theorem repeated {p : I → ℝ} (h : CutConstraints D.raw p) {i k : I}
    (eq : D.raw i = D.raw k) : p i = p k :=
  le_antisymm (D.repeated_le h eq) (D.repeated_le h eq.symm)

variable [Fintype I] [Fintype J]

def Single (u : I → ℝ) := Set.InjOn D.raw {i | u i ≠ 0}

omit [Fintype J] in
theorem coalesce (u : I → ℝ) (hu : D.UnmarkedSupport u) :
    ∃ v : I → ℝ, D.Single v ∧ D.UnmarkedSupport v ∧
      ∀ p : I → ℝ, (∀ i k, D.raw i = D.raw k → p i = p k) →
        (∑ i, v i * p i) = (∑ i, u i * p i) := by
  let choose := fun a : Set.range D.raw => a.property.choose
  let pick := fun i => choose ⟨D.raw i,i,rfl⟩
  have eq (i) : D.raw (pick i) = D.raw i := (show D.raw i ∈ Set.range D.raw from ⟨i,rfl⟩).choose_spec
  let v := collect pick u
  have hit (i) (hi : v i ≠ 0) : ∃ j, pick j = i ∧ u j ≠ 0 := by
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hi
    by_cases h : pick j = i
    · exact ⟨j,h,by simpa [h] using hj⟩
    · simp [h] at hj
  refine ⟨v,?_,?_,?_⟩
  · intro i hi k hk same
    obtain ⟨j,rfl,_⟩ := hit i hi
    obtain ⟨l,rfl,_⟩ := hit k hk
    exact congrArg choose (Subtype.ext ((eq j).symm.trans (same.trans (eq l))))
  · intro i hi
    obtain ⟨j,rfl,hj⟩ := hit i hi
    rw [eq]
    exact hu j hj
  · intro p hp
    unfold v
    rw [collect_sum]
    exact sum_congr rfl fun i _ => by rw [hp _ _ (eq i)]

def SingleTarget : Prop :=
  ∀ (u : I → ℝ) (r t w : J → ℝ), D.UnmarkedSupport u → D.Single u →
    (∀ j, 0 ≤ w j) → D.PriceVector u r t w

theorem first_single (h : D.SingleTarget) : D.FirstTarget := by
  intro u r t w hu hw
  obtain ⟨v,hs,hv,eq⟩ := D.coalesce u hu
  obtain ⟨x,p,hp,price⟩ := h v r t w hv hs hw
  refine ⟨x,p,hp,?_⟩
  have ht : D.required v r t w = D.required u r t w := by
    unfold required evaluation uniformValue third
    rw [eq (fun _ => 1) (fun _ _ _ => rfl),eq (fun _ => 7/12) (fun _ _ _ => rfl)]
  have hvp : D.firstValue v r t w x p = D.firstValue u r t w x p := by
    simp only [firstValue,ordinary,add_mul,sum_add_distrib]
    rw [eq (fun i => maskedValue (x (D.raw i)) (p i))
      (fun i k hk => by rw [hk,D.repeated hp hk])]
  rwa [ht,hvp] at price

/-- Each unmarked ordinary row is represented by at most one nonzero
coefficient when constructing the first comparison's donor plan. -/
def SingleDonors : Prop := ∀ (u : I → ℝ) (r t w : J → ℝ),
  D.UnmarkedSupport u → D.Single u → (∀ j, 0 ≤ w j) →
  ∃ P : Plan J A, D.Donors P u ∧
    ∀ j, D.requiredPrice j (w j) (r j) (t j) ≤ D.donorPrice P j (w j) (r j) (t j)

theorem first_of_single_donors (hh : D.Distinct) (g : D.Regular)
    (h : D.SingleDonors) : D.FirstTarget := by
  apply D.first_single
  intro u r t w hu hs hw
  obtain ⟨P,hP,hfund⟩ := h u r t w hu hs hw
  exact D.vector_of_donors hP hh g hu r t w hfund

end Reservations.Selection.System
#print axioms Reservations.Selection.System.first_of_single_donors
