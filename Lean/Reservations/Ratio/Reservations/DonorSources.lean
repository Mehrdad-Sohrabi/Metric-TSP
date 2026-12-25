import Reservations.ChildKeys

/-!
# Donor sources: the type-one excesses, `Support.sources`, and the child's lower sources

Manuscript §"Recovering the surplus at the lower slots" (lines 7460–7501). A
type-one owner `j` has a unique representation `h_j = p + a` by two donor slots.
A *source* at a donor slot is a lower bound `E·X` on its final excess above `-d`
(`E = 5/6`); it is capped at one. With `S = min(1, X_p + X_a)` the owner's excess
on its exempt panel `J_C` (key 55) or `J_B` (key 33) is `S` on that panel
(`panelExcess`). The manuscript's `D_C, D_B` are the constant fractions of `E·S`
with the means of (donor:means), which is `SingleSources.rebateC`/`rebateB`.

* `TypeOneData.toSingle` assembles a `SingleSources` from the donor sources. The
  remaining inputs are the counts (`loss`, `gain`, `need`, budgets) and the two
  mean bounds of (donor:means), stated as `meanC`, `meanB`.
* `support_sources` derives `Support.sources` from the global *source bound*
  `5/6·X ≤ surplus` at every donor slot.
* `LowerSources.ofParent` gives the lower sources of a type-three child from its
  type-one parent's donor sources (the child's lower slots are exactly the
  parent's donors); their sum bounds hold because a rebate is at most the
  excess, which is at most `X_p + X_a`.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
  {j : J}

/-- The clipped sum of two donor sources. -/
def clipSum (X₀ X₁ : Draw J A) : Draw J A := fun x s => min 1 (X₀ x s + X₁ x s)

/-- The excess of a type-one owner on its exempt panel with key `k`. -/
def panelExcess (p : D.Profile j) (k : ℕ) (X₀ X₁ : Draw J A) : Draw J A :=
  fun x s => p.event k x s * clipSum X₀ X₁ x s

omit [Fintype J] in
theorem clipSum_range {X₀ X₁ : Draw J A} (h₀ : ∀ x s, 0 ≤ X₀ x s) (h₁ : ∀ x s, 0 ≤ X₁ x s)
    (x : Mask A) (s : J → Bool) :
    0 ≤ clipSum X₀ X₁ x s ∧ clipSum X₀ X₁ x s ≤ 1 ∧ clipSum X₀ X₁ x s ≤ X₀ x s + X₁ x s :=
  ⟨le_min zero_le_one (add_nonneg (h₀ x s) (h₁ x s)), min_le_left _ _, min_le_right _ _⟩

omit [Fintype J] in
theorem panelExcess_range (p : D.Profile j) (k : ℕ) {X₀ X₁ : Draw J A}
    (h₀ : ∀ x s, 0 ≤ X₀ x s) (h₁ : ∀ x s, 0 ≤ X₁ x s) (x : Mask A) (s : J → Bool) :
    0 ≤ panelExcess p k X₀ X₁ x s ∧ panelExcess p k X₀ X₁ x s ≤ p.event k x s := by
  obtain ⟨c0, c1, _⟩ := clipSum_range h₀ h₁ x s
  unfold panelExcess
  exact ⟨mul_nonneg (ind_nonneg _) c0, mul_le_of_le_one_right (ind_nonneg _) c1⟩

omit [Fintype J] in
/-- The two exempt panels are disjoint, so the two excesses together are at most
the sum of the sources. -/
theorem panelExcess_le_sum (p : D.Profile j) {X₀ X₁ : Draw J A}
    (h₀ : ∀ x s, 0 ≤ X₀ x s) (h₁ : ∀ x s, 0 ≤ X₁ x s) (x : Mask A) (s : J → Bool) :
    panelExcess p 55 X₀ X₁ x s + panelExcess p 33 X₀ X₁ x s ≤ X₀ x s + X₁ x s := by
  obtain ⟨c0, c1, c2⟩ := clipSum_range h₀ h₁ x s
  have n0 := h₀ x s
  have n1 := h₁ x s
  unfold panelExcess Profile.event ind
  split_ifs with h1 h2 h2
  · exfalso
    omega
  · linarith
  · linarith
  · linarith

omit [Fintype J] in
/-- `Support.sources` at one representation: if five sixths of each donor source is
at most that donor's surplus, five sixths of the two excesses is at most the sum
of the surpluses. -/
theorem sources_of_donors (p : D.Profile j) {X₀ X₁ : Draw J A}
    (h₀ : ∀ x s, 0 ≤ X₀ x s) (h₁ : ∀ x s, 0 ≤ X₁ x s) {x : Mask A} {s : J → Bool}
    {σ₀ σ₁ : ℝ} (hp : 5/6 * X₀ x s ≤ σ₀) (ha : 5/6 * X₁ x s ≤ σ₁) :
    5/6 * (panelExcess p 55 X₀ X₁ x s + panelExcess p 33 X₀ X₁ x s) ≤ σ₀ + σ₁ := by
  have h := panelExcess_le_sum p h₀ h₁ x s
  linarith

/-- The data of a type-one statement whose exempt-panel excesses come from two
donor sources. The mean bounds `meanC`, `meanB` are the manuscript's
(donor:means) multiplied by the panel frequency `1/32` (`Profile.type1_freq`):
`takeC = (1/32)(1/8 + α/512)` and `takeB = (1/32)(β/256)`. -/
structure TypeOneData (p : D.Profile j) where
  numbers : Totals
  layout : number p.code = 100
  loss : D.collapse j ≤ (p.rates.c:ℝ)-numbers.τ/(4*16384*T)
  gain : (p.rates.g:ℝ)+numbers.e/(4*16384*T) ≤ D.gain j
  need : Bool → Draw J A
  need_range : ∀ C x s, 0 ≤ need C x s ∧ need C x s ≤ p.eligible x s
  budget : ∀ b C, D.stageMean j b C false (need C) ≤ numbers.refill C
  X₀ : Draw J A
  X₁ : Draw J A
  nn₀ : ∀ x s, 0 ≤ X₀ x s
  nn₁ : ∀ x s, 0 ≤ X₁ x s
  meanC : ∀ b C, numbers.takeC ≤ D.stageMean j b C (!C) (panelExcess p 55 X₀ X₁)
  meanB : ∀ b C, numbers.takeB ≤ D.stageMean j b C false (panelExcess p 33 X₀ X₁)

/-- The type-one statement of the data. -/
def TypeOneData.toSingle {p : D.Profile j} (d : TypeOneData p) : SingleSources p where
  numbers := d.numbers
  layout := d.layout
  loss := d.loss
  gain := d.gain
  need := d.need
  need_range := d.need_range
  budget := d.budget
  excessC := panelExcess p 55 d.X₀ d.X₁
  excessB := panelExcess p 33 d.X₀ d.X₁
  rangeC := panelExcess_range p 55 d.nn₀ d.nn₁
  rangeB := panelExcess_range p 33 d.nn₀ d.nn₁
  sourceC := d.meanC
  sourceB := d.meanB

/-- `Support.sources` for every type-one statement built from donor sources, from
the global source bound at its two donor slots. -/
theorem support_sources (Z : D.Family) (v : Statements Z)
    (src : J → Bool → Draw J A)
    (bound : ∀ i b x s, 5/6 * src i b x s ≤ surplus Z v i b x s)
    (built : ∀ (j : J) (t : SingleSources (Z j)), v j = .single t →
      ∀ (x : Mask A) (s : J → Bool) (i k : J) (b c : Bool),
      x (D.mark j) = 0 → D.ht k < D.ht i → D.mark j = D.value i b + D.value k c →
      t.excessC x s + t.excessB x s ≤ src i b x s + src k c x s) :
    ∀ (j : J) (t : SingleSources (Z j)), v j = .single t →
      ∀ (x : Mask A) (s : J → Bool) (i k : J) (b c : Bool),
      x (D.mark j) = 0 → D.ht k < D.ht i →
      D.mark j = D.value i b + D.value k c →
      5/6*(t.excessC x s+t.excessB x s) ≤ surplus Z v i b x s + surplus Z v k c x s := by
  intro j t hv x s i k b c act hk eq
  have h := built j t hv x s i k b c act hk eq
  have h1 := bound i b x s
  have h2 := bound k c x s
  linarith

/-- The `built` hypothesis of `support_sources` holds for a statement made by
`TypeOneData.toSingle` when its two sources are the slot sources of its donors. -/
theorem built_of_data {p : D.Profile j} (d : TypeOneData p) (src : J → Bool → Draw J A)
    {i k : J} {b c : Bool} (h₀ : d.X₀ = src i b) (h₁ : d.X₁ = src k c)
    (x : Mask A) (s : J → Bool) :
    d.toSingle.excessC x s + d.toSingle.excessB x s ≤ src i b x s + src k c x s := by
  have h := panelExcess_le_sum p d.nn₀ d.nn₁ x s
  rw [h₀, h₁] at h
  change panelExcess p 55 d.X₀ d.X₁ x s + panelExcess p 33 d.X₀ d.X₁ x s ≤ _
  rw [h₀, h₁]
  exact h

namespace LowerSources
variable {P : D.Doubled j} {q : D.SinglePair P.i}

/-- The lower sources of a type-three child, taken from its type-one parent's two
donor sources (in either order, chosen by `swap` so that the parent designation
selects the source of the paired lower slot). The sum bounds hold since a rebate
is at most the excess, which is at most the sum of the two sources. -/
def ofParent (d : TypeOneData (Profile.single q)) (swap : Bool)
    (free₀ : CoinFree P.i d.X₀) (free₁ : CoinFree P.i d.X₁) :
    LowerSources P q d.toSingle where
  L₀ := if swap then d.X₁ else d.X₀
  L₁ := if swap then d.X₀ else d.X₁
  nn₀ := by cases swap <;> simp [d.nn₀, d.nn₁]
  nn₁ := by cases swap <;> simp [d.nn₀, d.nn₁]
  free₀ := by cases swap <;> simpa using (by first | exact free₁ | exact free₀)
  free₁ := by cases swap <;> simpa using (by first | exact free₀ | exact free₁)
  sumB := by
    intro x s _
    have hr := (d.toSingle.rebateB_limits false false x s).2
    have hs := panelExcess_le_sum (Profile.single q) d.nn₀ d.nn₁ x s
    have h55 := (panelExcess_range (Profile.single q) 55 d.nn₀ d.nn₁ x s).1
    change d.toSingle.rebateB false false x s ≤ panelExcess (Profile.single q) 33 d.X₀ d.X₁ x s
      at hr
    cases swap <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith
  sumC := by
    intro x s _
    have hr := (d.toSingle.rebateC_limits false true x s).2
    have hs := panelExcess_le_sum (Profile.single q) d.nn₀ d.nn₁ x s
    have h33 := (panelExcess_range (Profile.single q) 33 d.nn₀ d.nn₁ x s).1
    change d.toSingle.rebateC false true x s ≤ panelExcess (Profile.single q) 55 d.X₀ d.X₁ x s
      at hr
    cases swap <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith

end LowerSources
end Reservations.Selection.System
