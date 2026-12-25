import Reservations.TransferChild
import Reservations.TransferFloor

/-!
# An owner plan with the selection probabilities separated

The reimbursements in Section 13 use only the first mask.
Estimates for the increasing selection pass are supplied separately.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1650000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

namespace Transfer
variable [Fintype J] {j : J}
/-- The data of a type-one statement whose exempt-panel excesses come from two
donor sources. The mean bounds `meanC`, `meanB` are the manuscript's
(donor:means) multiplied by the panel frequency `1/32` (`Profile.type1_freq`):
`takeC = (1/32)(1/8 + α/512)` and `takeB = (1/32)(β/256)`. -/
structure TypeOneData (p : D.Profile j) where
  numbers : Totals
  layout : number p.code = 100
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
def TypeOneData.toSingle {p : D.Profile j} (d : TypeOneData p) : SingleRebate p where
  numbers := d.numbers
  layout := d.layout
  need := d.need
  need_range := d.need_range
  budget := d.budget
  excessC := panelExcess p 55 d.X₀ d.X₁
  excessB := panelExcess p 33 d.X₀ d.X₁
  rangeC := panelExcess_range p 55 d.nn₀ d.nn₁
  rangeB := panelExcess_range p 33 d.nn₀ d.nn₁
  sourceC := d.meanC
  sourceB := d.meanB
/-- The data of all statements apart from their sources. -/
structure OwnerPlan (Z : D.Family) where
  zeroNeed : J → Draw J A
  zeroRange : ∀ j x s, 0 ≤ zeroNeed j x s ∧ zeroNeed j x s ≤ 1
  zeroBudget : ∀ j (no : ¬ D.Represented (D.mark j)), Z j = .empty no →
    ∀ b C, D.stageMean j b C false (zeroNeed j) ≤ 1/2
  numbers : J → Totals
  need : J → Bool → Draw J A
  needRange : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    ∀ C x s, 0 ≤ need j C x s ∧ need j C x s ≤ (Profile.single q).eligible x s
  budget : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    ∀ b C, D.stageMean j b C false (need j C) ≤ (numbers j).refill C

namespace OwnerPlan
variable {Z : D.Family} (w : OwnerPlan Z)

/-- The floors of the statements, fixed in advance from the plan. -/
def floor (j : J) (b : Bool) : Draw J A := fun x s =>
  if number (Z j).code = 0 then
    5/6 * D.extendFee j b (decide (x (D.value j b) = 0)) (w.zeroNeed j) (fun _ _ => 1) (1/2) x s
  else if number (Z j).code = 100 then
    5/6 * (D.extendFee j b (decide (x (D.value j b) = 0))
      (w.need j (decide (x (D.value j b) = 0))) (Z j).eligible
      ((w.numbers j).refill (decide (x (D.value j b) = 0))) x s - (Z j).event 33 x s)
  else 0

/-- The plan's sources, minimised over the designation of `l`. -/
def src (l : J) : J → Bool → Draw J A := fun k c => freeMin l (slotSourceF Z w.floor k c)

theorem slotSourceF_range (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ slotSourceF Z w.floor i b x s ∧ slotSourceF Z w.floor i b x s ≤ 1 := by
  unfold slotSourceF
  split_ifs
  · norm_num
  · norm_num
  · exact ⟨le_min zero_le_one (div_nonneg (le_max_left _ _) (by norm_num)), min_le_left _ _⟩

theorem src_range (l k : J) (c : Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ w.src l k c x s ∧ w.src l k c x s ≤ 1 :=
  freeMin_range l (w.slotSourceF_range k c) x s

theorem src_free (l k : J) (c : Bool) : CoinFree l (w.src l k c) := freeMin_coinFree l _

end OwnerPlan

/-- The mean bounds of (donor:means) for the plan's sources. -/
structure MeanBounds {Z : D.Family} (w : OwnerPlan Z) : Prop where
  meanC : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j → ∀ b C,
    (w.numbers j).takeC ≤ D.stageMean j b C (!C)
      (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b))
  meanB : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j → ∀ b C,
    (w.numbers j).takeB ≤ D.stageMean j b C false
      (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b))

/-- `early` of the parent's B excess at each child of a type-one parent. -/
structure EarlyBounds {Z : D.Family} (w : OwnerPlan Z) : Prop where
  early : ∀ j (P : D.Doubled j) (q : D.SinglePair P.i), Z j = .double P → Z P.i = .single q →
    ¬ D.pairedChild P.i →
    Balanced D j (panelExcess (Profile.single q) 33 (w.src P.i q.k q.c) (w.src P.i q.i q.b))


section Build
variable {Z : D.Family} (w : OwnerPlan Z) (m : MeanBounds w) (e : EarlyBounds w)
  (hh : D.Distinct)

/-- The type-one data of an owner from the plan: its sources are the plan's sources at its two
donors. -/
def typeOneData (j : J) (q : D.SinglePair j) (hz : Z j = .single q) (hp : ¬ D.pairedChild j) :
    TypeOneData (Profile.single q) where
  numbers := w.numbers j
  layout := code_single q hp
  need := w.need j
  need_range := w.needRange j q hz hp
  budget := w.budget j q hz hp
  X₀ := w.src j q.k q.c
  X₁ := w.src j q.i q.b
  nn₀ := fun x s => (w.src_range j q.k q.c x s).1
  nn₁ := fun x s => (w.src_range j q.i q.b x s).1
  meanC := m.meanC j q hz hp
  meanB := m.meanB j q hz hp

/-- Lower sources of a child from any nonnegative, designation-free family of sources that the
parent also uses. -/
def lowerOf {j : J} (P : D.Doubled j) (q : D.SinglePair P.i) (X : J → Bool → Draw J A)
    (nn : ∀ k c x s, 0 ≤ X k c x s) (free : ∀ k c, CoinFree P.i (X k c))
    (d : TypeOneData (Profile.single q)) (h₀ : d.X₀ = X q.k q.c) (h₁ : d.X₁ = X q.i q.b) :
    LowerSources P q d.toSingle where
  L₀ := pairedSrc P X true
  L₁ := pairedSrc P X false
  nn₀ := by
    intro x s
    unfold pairedSrc
    split
    · exact nn _ _ x s
    · exact nn _ _ x s
  nn₁ := by
    intro x s
    unfold pairedSrc
    split
    · exact nn _ _ x s
    · exact nn _ _ x s
  free₀ := by
    unfold pairedSrc
    split
    · exact free _ _
    · exact free _ _
  free₁ := by
    unfold pairedSrc
    split
    · exact free _ _
    · exact free _ _
  sumB := by
    intro x s _
    have hr := (d.toSingle.rebateB_limits false false x s).2
    have hs := panelExcess_le_sum (Profile.single q) d.nn₀ d.nn₁ x s
    have h55 := (panelExcess_range (Profile.single q) 55 d.nn₀ d.nn₁ x s).1
    change d.toSingle.rebateB false false x s ≤ panelExcess (Profile.single q) 33 d.X₀ d.X₁ x s
      at hr
    have hsum := pairedSrc_sum_of hh P q X x s
    rw [h₀, h₁] at hs h55 hr
    linarith
  sumC := by
    intro x s _
    have hr := (d.toSingle.rebateC_limits false true x s).2
    have hs := panelExcess_le_sum (Profile.single q) d.nn₀ d.nn₁ x s
    have h33 := (panelExcess_range (Profile.single q) 33 d.nn₀ d.nn₁ x s).1
    change d.toSingle.rebateC false true x s ≤ panelExcess (Profile.single q) 55 d.X₀ d.X₁ x s
      at hr
    have hsum := pairedSrc_sum_of hh P q X x s
    rw [h₀, h₁] at hs h33 hr
    linarith

/-- The excesses of a type-one statement from the plan do not depend on its designation. -/
theorem typeOneData_free (j : J) (q : D.SinglePair j) (hz : Z j = .single q)
    (hp : ¬ D.pairedChild j) :
    CoinFree j (typeOneData w m j q hz hp).toSingle.excessB ∧
      CoinFree j (typeOneData w m j q hz hp).toSingle.excessC :=
  ⟨panelExcess_free q 33 (donors_ne q).1 (donors_ne q).2 (w.src_free j _ _) (w.src_free j _ _),
    panelExcess_free q 55 (donors_ne q).1 (donors_ne q).2 (w.src_free j _ _) (w.src_free j _ _)⟩

/-- The lower sources of a child of a type-one parent from the plan. -/
def childLowerP {j : J} (P : D.Doubled j) (q : D.SinglePair P.i) (hz' : Z P.i = .single q)
    (hp : ¬ D.pairedChild P.i) : LowerSources P q (typeOneData w m P.i q hz' hp).toSingle :=
  lowerOf hh P q (w.src P.i) (fun k c x s => (w.src_range P.i k c x s).1)
    (fun k c => w.src_free P.i k c) (typeOneData w m P.i q hz' hp) rfl rfl

/-- The child statement of a child of a type-one parent. -/
def childData {j : J} (P : D.Doubled j) (q : D.SinglePair P.i) (hz : Z j = .double P)
    (hz' : Z P.i = .single q) (hp : ¬ D.pairedChild P.i) : ChildRebate (Profile.double P) :=
  (childLowerP w m hh P q hz' hp).childSources hh (code_double_one P q hp)
    (typeOneData_free w m P.i q hz' hp).1 (typeOneData_free w m P.i q hz' hp).2
    (e.early j P q hz hz' hp)

/-- The statement of a double owner, by the parent's profile. -/
def childP {j : J} (P : D.Doubled j) (hz : Z j = .double P) :
    (p : D.Profile P.i) → Z P.i = p → Reimbursement (Profile.double P) (w.numbers j)
  | .single q, hz' =>
    if hp : D.pairedChild P.i then
      .plain (by have := code_double P; omega)
    else .child (childData w m e hh P q hz hz' hp)
  | .empty _, _ => .plain (by have := code_double P; omega)
  | .double _, _ => .plain (by have := code_double P; omega)

/-- The statement of an owner, by its profile. -/
def stmtP (j : J) : (p : D.Profile j) → Z j = p → Reimbursement p (w.numbers j)
  | .empty no, hz => .zero ⟨code_empty no, w.zeroNeed j, w.zeroRange j, w.zeroBudget j no hz⟩
  | .single q, hz =>
    if hp : D.pairedChild j then

      .plain (by rw [code_single_paired q hp])
    else .single (typeOneData w m j q hz hp).toSingle rfl
  | .double P, hz => childP w m e hh P hz (Z P.i) rfl

/-- The statements of the plan. -/
def statements : Reimbursements Z w.numbers := fun j => stmtP w m e hh j (Z j) rfl

end Build


section Facts
variable {Z : D.Family} (w : OwnerPlan Z) (m : MeanBounds w) (e : EarlyBounds w)
  (hh : D.Distinct)

theorem childP_negFloor {j : J} (P : D.Doubled j) (hz : Z j = .double P) (p : D.Profile P.i)
    (hz' : Z P.i = p) (b : Bool) (x : Mask A) (s : J → Bool) :
    (childP w m e hh P hz p hz').negFloor b x s = 0 := by
  cases p with
  | single q =>
    by_cases hp : D.pairedChild P.i
    · simp only [childP, hp, dite_true]
      rfl
    · simp only [childP, hp, dite_false]
      rfl
  | empty _ => rfl
  | double _ => rfl

/-- The floors of the plan's statements are the plan's floors. -/
theorem stmtP_negFloor (j : J) (p : D.Profile j) (hz : Z j = p) :
    (stmtP w m e hh j p hz).negFloor = w.floor j := by
  funext b x s
  unfold OwnerPlan.floor
  rw [hz]
  cases p with
  | empty no =>
    simp [stmtP, Reimbursement.negFloor, ZeroSources.raise, code_empty]
  | single q =>
    by_cases hp : D.pairedChild j
    · simp [stmtP, hp, Reimbursement.negFloor, code_single_paired q hp]
    · simp [stmtP, hp, Reimbursement.negFloor, code_single q hp, SingleRebate.raise,
        TypeOneData.toSingle, typeOneData]
  | double P =>
    have h3 := code_double P
    have n0 : number (Profile.double P).code ≠ 0 := by omega
    have n1 : number (Profile.double P).code ≠ 100 := by omega
    simp only [stmtP, childP_negFloor, n0, n1, ite_false]

theorem statements_negFloor (j : J) :
    (statements w m e hh j).negFloor = w.floor j :=
  stmtP_negFloor w m e hh j (Z j) rfl


end Facts

section Cover
variable {Z : D.Family} (w : OwnerPlan Z)

/-- The request of an owner under the plan: its type-zero `need`, its type-one `need` in the
state of its true slot, and zero otherwise. -/
def OwnerPlan.request (j : J) : Draw J A := fun x s =>
  if number (Z j).code = 0 then w.zeroNeed j x s
  else if number (Z j).code = 100 then w.need j (decide (x (D.value j true) = 0)) x s
  else 0

/-- What an owner has available for the events under the plan. -/
def OwnerPlan.available (j : J) : Draw J A := fun x s =>
  if (Z j).protectedAt x s then 1 else w.request j x s

variable (m : MeanBounds w) (e : EarlyBounds w) (hh : D.Distinct)

theorem childP_request {j : J} (P : D.Doubled j) (hz : Z j = .double P) (p : D.Profile P.i)
    (hz' : Z P.i = p) (x : Mask A) (s : J → Bool) :
    (childP w m e hh P hz p hz').request x s = 0 := by
  cases p with
  | single q =>
    by_cases hp : D.pairedChild P.i
    · simp only [childP, hp, dite_true]
      rfl
    · simp only [childP, hp, dite_false]
      rfl
  | empty _ => rfl
  | double _ => rfl

theorem stmtP_request (j : J) (p : D.Profile j) (hz : Z j = p) (x : Mask A) (s : J → Bool) :
    (stmtP w m e hh j p hz).request x s = w.request j x s := by
  unfold OwnerPlan.request
  rw [hz]
  cases p with
  | empty no => simp [stmtP, Reimbursement.request, code_empty]
  | single q =>
    by_cases hp : D.pairedChild j
    · simp only [stmtP, hp, dite_true, code_single_paired q hp]
      rfl
    · simp [stmtP, hp, Reimbursement.request, code_single q hp, TypeOneData.toSingle, typeOneData]
  | double P =>
    have h3 := code_double P
    have n0 : number (Profile.double P).code ≠ 0 := by omega
    have n1 : number (Profile.double P).code ≠ 100 := by omega
    simp only [stmtP, childP_request, n0, n1, ite_false]

theorem statements_available (j : J) (x : Mask A) (s : J → Bool) :
    (statements w m e hh j).available x s = w.available j x s := by
  unfold Reimbursement.available OwnerPlan.available
  rw [show (statements w m e hh j).request x s = w.request j x s from
    stmtP_request w m e hh j (Z j) rfl x s]


end Cover
end Transfer

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Transfer.statements_negFloor
#print axioms Reservations.Selection.System.Transfer.stmtP_request
