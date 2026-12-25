import Reservations.Signed
import Reservations.Cover

/-!
# Interface between the three signed comparisons and the tour bound

The graph-dependent comparison inequalities are explicit hypotheses.
The signed weights, comparison scores and mass used here are rationals.
The proof uses the layout computations and deterministic averaging from
Reservations.Signed. The real extension is supplied by Reservations.Cover.
-/

noncomputable section
namespace Reservations.Cover

open Finset TSPGap RecursiveTSP.Pricing

variable {I K ρ Y : Type} [DecidableEq ρ] [Fintype ρ] [Zero ρ]

/-- This is the remaining comparison estimate on the particular row system.
The mask and join algorithms must supply the three functionals and their
bounds. Rows outside the support receive zero weight. -/
def ThreeComparisons (R : Rows I K ρ) (hit : Y → ρ → Bool) : Prop :=
  ∃ kind : ρ → Signed.Kind,
    (∀ r l, kind r = .mark l → ¬ R.Ordinary r) ∧
    ∀ w : ρ → ℚ, (∀ r, ¬ R.Ordinary r → 0 ≤ w r) →
      (∀ r, ¬ R.Ordinary r → (∀ i, R.mark i ≠ r) → w r = 0) →
      ∃ y₁ y₂ y₃ : Y, ∃ idealThird : ℚ,
        (∑ r ∈ univ.erase 0, Signed.rowPrice (w r) (kind r)*w r) ≤
          Signed.mix (∑ r ∈ univ.erase 0, if hit y₁ r then w r else 0)
            (∑ r ∈ univ.erase 0, if hit y₂ r then w r else 0) idealThird ∧
        idealThird - Signed.truncation*(∑ r ∈ univ.erase 0, |w r|) ≤
          ∑ r ∈ univ.erase 0, if hit y₃ r then w r else 0

omit [DecidableEq ρ] [Fintype ρ] [Zero ρ] in
theorem list_total (s : Finset ρ) (f : ρ → ℚ) :
    (s.toList.map f).sum = ∑ r ∈ s, f r := by
  simp

theorem projectionRat_of_comparisons (R : Rows I K ρ) (hit : Y → ρ → Bool)
    (h : ThreeComparisons R hit) : ProjectionRat R hit := by
  obtain ⟨kind, hs, hscores⟩ := h
  intro w hw hz
  obtain ⟨y₁, y₂, y₃, idealThird, hscore, hloss⟩ := hscores w hw hz
  let rows := ((univ : Finset ρ).erase 0).toList
  have ok : ∀ r ∈ rows, Signed.Allowed (w r) (kind r) := by
    intro r _
    cases hkind : kind r with
    | nonslot => exact True.intro
    | slot _ _ => exact True.intro
    | mark l => exact hw r (hs r l hkind)
  have h₀ : Signed.comparisonValue rows w kind ≤
      Signed.mix (Signed.score rows w hit y₁) (Signed.score rows w hit y₂) idealThird := by
    simpa only [Signed.comparisonValue, Signed.score, rows, list_total] using hscore
  have abs_weight (r : ρ) : |w r| = if 0 ≤ w r then w r else -w r := by
    split
    · exact abs_of_nonneg (by assumption)
    · exact abs_of_neg (lt_of_not_ge (by assumption))
  have h₁ : idealThird - Signed.truncation*Signed.totalMass rows w ≤
      Signed.score rows w hit y₃ := by
    simpa only [Signed.totalMass, Signed.score, rows, list_total, abs_weight] using hloss
  obtain ⟨y, _, hy⟩ := Signed.projection_of_comparisons rows w kind hit
    y₁ y₂ y₃ idealThird ok h₀ h₁
  refine ⟨y, ?_⟩
  simpa only [Signed.target, Signed.totalWeight, Signed.score, rows, list_total] using hy

theorem projection_of_comparisons (R : Rows I K ρ) (hit : Y → ρ → Bool)
    (h : ThreeComparisons R hit) : Projection R hit :=
  (projectionRat_of_comparisons R hit h).real

variable {n : ℕ} [Fintype I] [Fintype K]

/-- The conclusion after composing the rational price calculation, passage
to real weights, even subgraph repair, Euler traversal and shortcutting. -/
theorem Groups.tour_of_comparisons {V J : Type} (c : Edge n → ℝ)
    (G : Groups n I K) (hn : 3 ≤ n) (hc : IsMetric c)
    (hl : G.Loopless) (hs : Spans G Set.univ) (hm : G.Cheapest c)
    (hM : G.minimum c ≤ mu) (B : Basis V I J) (R : Rows I K ρ)
    (column : J → ρ → Bool) (hd : B.Deletable) (hf : B.Fundamental R column)
    (h₀ : ∀ j, column j 0 = false)
    (hx : ∀ j i, column j (R.mark i) = (column j (R.left i) ^^ column j (R.right i)))
    (he : ∀ j v, Even (mdeg (G.used (R.read (column j))) v))
    (hp : ThreeComparisons R (mask column))
    {lp : ℝ} (hcost : p*G.physical c + (2-3*p)*G.minimum c ≤ lp) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ lp + mu*(p-pHat) :=
  G.tour_of_cycles c hn hc hl hs hm hM B R column hd hf h₀ hx he
    (projectionRat_of_comparisons R (mask column) hp) hcost

end Reservations.Cover
