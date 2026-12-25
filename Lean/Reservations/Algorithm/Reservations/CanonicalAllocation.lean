import Reservations.DoubleEvents

/-!
# The allocation route reduced to its canonical obligations

Fix the needs of an owner plan to the canonical requirements, with the shared pairs moved off
the doubles (`requirementS (S.dropDouble reg hh)`). What then remains of the plan is
`CanonicalData`: static pair shares, the owners' numbers, the loss and gain fields, and the two
budgets of the canonical needs. `CanonicalData.plan` is the resulting `OwnerPlan`.
`CanonicalData.cover_early` discharges `EventCoverPlan` and `EarlyBounds` for it, given only
protection at layout 200 (`TwoProtected`). `allocations_of_canonical` gives `Allocations` from
canonical data, its mean bounds and `TwoProtected`.

So the allocation route now needs exactly: the fields of `CanonicalData` (the type-0 budget
`≤ 1/2`, the type-1 budget `≤ refill`, loss, `gainOne`, the plain and child gains), `MeanBounds`
of the canonical plan, and `TwoProtected` (the manuscript's exclusion of type-2 events).
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

/-- What remains of an owner plan once its needs are the canonical requirements. -/
structure CanonicalData (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) where
  S : D.PairShares
  numbers : J → Totals
  zeroBudget : ∀ j (no : ¬ D.Represented (D.mark j)), Z j = .empty no →
    ∀ b C, D.stageMean j b C false (requirementS (S.dropDouble reg hh) j) ≤ 1/2
  loss : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    D.collapse j ≤ ((Profile.single q).rates.c:ℝ) - (numbers j).τ/(4*16384*T)
  gainOne : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    ((Profile.single q).rates.g:ℝ) + (numbers j).e/(4*16384*T) ≤ D.gain j
  budget : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j → ∀ b C,
    D.stageMean j b C false
      (fun x s => (Z j).eligible x s * requirementS (S.dropDouble reg hh) j x s) ≤
      (numbers j).refill C
  gain : ∀ j (p : D.Profile j), Z j = p → 200 ≤ number p.code → (p.rates.g:ℝ) ≤ D.gain j

namespace CanonicalData
variable {reg : D.Regular} {hh : D.Distinct} {Z : D.Family} (c : CanonicalData reg hh Z)

/-- The owner plan of canonical data: type-zero need `requirementS`, type-one need
`eligible · requirementS`, with the pairs moved off the doubles. -/
def plan : OwnerPlan Z where
  zeroNeed j := requirementS (c.S.dropDouble reg hh) j
  zeroRange j x s := requirementS_range (c.S.dropDouble reg hh) j x s
  zeroBudget := c.zeroBudget
  numbers := c.numbers
  need j _ := fun x s => (Z j).eligible x s * requirementS (c.S.dropDouble reg hh) j x s
  loss := c.loss
  gainOne := c.gainOne
  needRange j q hz _ C x s := by
    have hr := requirementS_range (c.S.dropDouble reg hh) j x s
    have he0 : 0 ≤ (Z j).eligible x s := ind_nonneg _
    rw [← hz]
    exact ⟨mul_nonneg he0 hr.1, mul_le_of_le_one_right he0 hr.2⟩
  budget := c.budget
  gain := c.gain

/-- Each paired-child owner (layout 200) is protected wherever its canonical need is positive. -/
def TwoProtected : Prop :=
  ∀ j (q : D.SinglePair j), Z j = .single q → D.pairedChild j → ∀ x s,
    0 < requirementS (c.S.dropDouble reg hh) j x s → (Z j).protectedAt x s

/-- **The canonical plan covers every event and satisfies `early`**, given protection at
layout 200. -/
theorem cover_early (two : c.TwoProtected) : EventCoverPlan c.plan ∧ EarlyBounds c.plan :=
  shares_cover_early_two reg hh c.S c.plan (fun _ => rfl) (fun _ _ => rfl) two

end CanonicalData

end Reservations.Selection.System

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Reservations.Selection.System
open scoped Classical
variable {n : ℕ} {I K E : Type} [Fintype I] {G : Groups n I K} (A : Physical G E)
    [Fintype E] {f : Sides (I := I) (n := n)} {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

/-- **`Allocations` from canonical data**, its mean bounds and protection at layout 200. -/
theorem allocations_of_canonical
    (h : ∀ (reg : o.system.Regular) (hh : o.system.Distinct),
      ∃ (Z : o.system.Family) (c : CanonicalData reg hh Z), MeanBounds c.plan ∧ c.TwoProtected) :
    A.Allocations o :=
  allocations_of_plan A o (fun reg hh => by
    obtain ⟨Z, c, m, two⟩ := h reg hh
    exact ⟨Z, c.plan, m, (c.cover_early two).2, (c.cover_early two).1⟩)

end Reservations.Cover.CycleTree.Physical
