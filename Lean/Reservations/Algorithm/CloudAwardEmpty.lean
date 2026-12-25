import CloudAwardEmptyLimits
import CloudSecondUnrep
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Acceptance budgets of an unrepresented mark -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select.Award
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k t : J} {b e : Bool}
    {a : A} {d : Option A} {m : ℕ}


variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i))
include H g hb

theorem residual_price : ResidualPrice C μ := by
  intro d j m a hd hm hs ha h₀ hn hu
  have h : ∀ d', Good D d' → cost μ d' (fun z => C.inSpan z a) ≤ 1/16 := by
    intro d' good
    cases d' with
    | none => rw [cost_none]; exact H.unrep g hb hs h₀ hn hu
    | some u =>
      rw [cost_some H]
      linarith only [H.unrep_cond g hb hs h₀ hn hu (good u rfl)]
  exact (fresh_row H hd hm hs ha h).trans (by norm_num)

theorem unrep_subset (hd : Narrow D d) (j : J) (b : Bool) (hu : ¬D.Represented (D.mark j))
    (U : Finset A) (hU : U ⊆ C.δ.red j b) :
    cost μ d (fun z => dry D j z ∧ (C.inSpan z (D.mark j) ∨
      (∃ S ∈ D.commonTests j, ∀ v ∈ S, C.inSpan z v) ∨ ∃ c ∈ U, C.inSpan z (D.mark j + c))) ≤
    3/32 + U.card / 16 :=
  limited_subset H g hb (residual_price H g hb) hd j b hu U hU

theorem unrep_partial (hd : Narrow D d) (j : J) (b : Bool) (hu : ¬D.Represented (D.mark j))
    (U : Finset A) (hU : U ⊆ C.δ.red j b) :
    cost μ d (fun z => lost C j b z ∧ ∀ c ∈ U, ¬ opp C j c z) ≤ 7/32 - U.card/16 :=
  limited_partial H g hb (residual_price H g hb) hd j b hu U hU

theorem unrep_loss (hd : Narrow D d) (j : J) (b : Bool) (hu : ¬D.Represented (D.mark j)) :
    cost μ d (lost C j b) ≤ 7/32 :=
  limited_loss H g hb (residual_price H g hb) hd j b hu

end Reservations.Paper.Fair.Search.Select.Award
#print axioms Reservations.Paper.Fair.Search.Select.Award.unrep_subset
#print axioms Reservations.Paper.Fair.Search.Select.Award.unrep_loss
