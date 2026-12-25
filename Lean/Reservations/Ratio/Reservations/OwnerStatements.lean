import Reservations.SlotSources
import Reservations.PurchasedAllocation

/-!
# Building the statements owner by owner

The statements of `LocalAllocation` are built from per-owner data, by profile:

* an unrepresented owner (layout `000`) gets the type-zero statement of its `need`;
* a type-one owner (layout `100`) gets the type-one statement whose sources are the slot sources
  of its two donors (as in `typeOneOf`);
* a child of a type-one parent (layouts `310`, `311`) gets the child statement whose lower
  sources are the parent's sources (as in `childLower`);
* every other owner (layouts `200`, `32x`, `33x`) gets the plain statement.

The sources are computed from floors fixed in advance by the plan (`OwnerPlan.floor`), so the
construction is not recursive (`slotSource_eq_F`). The plan's data are exactly the remaining
inputs of the allocation route:

* `OwnerPlan`: the `need` functions with their budgets, the type-one numbers, `loss` and
  `gain`, and the gains of the plain and child statements;
* `MeanBounds`: the two mean bounds of (donor:means) for the plan's sources;
* `EarlyBounds`: `early` of the parent's B excess at each child;
* `EventCoverPlan`: the event cover, stated with the plan's requests.

`localAllocation_of_plan` derives `D.LocalAllocation` from these four.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

section Codes

omit [Fintype J] in
theorem code_empty {j : J} (no : ¬ D.Represented (D.mark j)) :
    number (Profile.empty no : D.Profile j).code = 0 := rfl

omit [Fintype J] in
theorem code_single {j : J} (q : D.SinglePair j) (hp : ¬ D.pairedChild j) :
    number (Profile.single q).code = 100 := by
  simp [Profile.code, hp, number]

omit [Fintype J] in
theorem code_single_paired {j : J} (q : D.SinglePair j) (hp : D.pairedChild j) :
    number (Profile.single q).code = 200 := by
  simp [Profile.code, hp, number]

omit [Fintype J] in
theorem code_double {j : J} (P : D.Doubled j) : 300 ≤ number (Profile.double P).code :=
  P.bounds.1

omit [Fintype J] in
/-- A double owner whose parent is a type-one owner has layout `31x`. -/
theorem code_double_one {j : J} (P : D.Doubled j) (q : D.SinglePair P.i)
    (hp : ¬ D.pairedChild P.i) : number (Profile.double P).code / 10 = 31 := by
  have hk : D.kind P.i = 1 := by
    have h := (Profile.single q).kind_eq
    rw [code_single q hp] at h
    omega
  have h1 := P.index
  have h2 := P.bounds.2.2.1
  rw [hk] at h1
  omega

end Codes

/-- The data of all statements apart from their sources. -/
structure OwnerPlan (Z : D.Family) where
  zeroNeed : J → Draw J A
  zeroRange : ∀ j x s, 0 ≤ zeroNeed j x s ∧ zeroNeed j x s ≤ 1
  zeroBudget : ∀ j (no : ¬ D.Represented (D.mark j)), Z j = .empty no →
    ∀ b C, D.stageMean j b C false (zeroNeed j) ≤ 1/2
  numbers : J → Totals
  need : J → Bool → Draw J A
  loss : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    D.collapse j ≤ ((Profile.single q).rates.c:ℝ) - (numbers j).τ/(4*16384*T)
  gainOne : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    ((Profile.single q).rates.g:ℝ) + (numbers j).e/(4*16384*T) ≤ D.gain j
  needRange : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    ∀ C x s, 0 ≤ need j C x s ∧ need j C x s ≤ (Profile.single q).eligible x s
  budget : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    ∀ b C, D.stageMean j b C false (need j C) ≤ (numbers j).refill C
  gain : ∀ j (p : D.Profile j), Z j = p → 200 ≤ number p.code → (p.rates.g:ℝ) ≤ D.gain j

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
    D.early j (panelExcess (Profile.single q) 33 (w.src P.i q.k q.c) (w.src P.i q.i q.b))


section Build
variable {Z : D.Family} (w : OwnerPlan Z) (m : MeanBounds w) (e : EarlyBounds w)
  (hh : D.Distinct)

/-- The type-one data of an owner from the plan: its sources are the plan's sources at its two
donors. -/
def typeOneData (j : J) (q : D.SinglePair j) (hz : Z j = .single q) (hp : ¬ D.pairedChild j) :
    TypeOneData (Profile.single q) where
  numbers := w.numbers j
  layout := code_single q hp
  loss := w.loss j q hz hp
  gain := w.gainOne j q hz hp
  need := w.need j
  need_range := w.needRange j q hz hp
  budget := w.budget j q hz hp
  X₀ := w.src j q.k q.c
  X₁ := w.src j q.i q.b
  nn₀ := fun x s => (w.src_range j q.k q.c x s).1
  nn₁ := fun x s => (w.src_range j q.i q.b x s).1
  meanC := m.meanC j q hz hp
  meanB := m.meanB j q hz hp

omit [Fintype J] in
theorem pairedSrc_sum_of (hh : D.Distinct) {j : J} (P : D.Doubled j) (q : D.SinglePair P.i)
    (X : J → Bool → Draw J A) (x : Mask A) (s : J → Bool) :
    pairedSrc P X true x s + pairedSrc P X false x s = X q.k q.c x s + X q.i q.b x s := by
  obtain ⟨hl, hc, hk, hb⟩ := double_donors hh P q
  unfold pairedSrc
  cases hd : P.d
  · simp only [Bool.true_eq_false, ite_true, ite_false, hl, hc, hk, hb]
  · simp only [Bool.false_eq_true, ite_true, ite_false, hl, hc, hk, hb]
    ring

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

omit [Fintype J] in
theorem donors_ne {l : J} (q : D.SinglePair l) : l ≠ q.i ∧ l ≠ q.k := by
  constructor
  · intro e
    have hlt : D.ht q.i < D.ht l := q.earlier.trans q.below
    rw [← e] at hlt
    exact lt_irrefl _ hlt
  · intro e
    have hlt : D.ht q.k < D.ht l := q.below
    rw [← e] at hlt
    exact lt_irrefl _ hlt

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
    (hz' : Z P.i = .single q) (hp : ¬ D.pairedChild P.i) : ChildSources (Profile.double P) :=
  (childLowerP w m hh P q hz' hp).childSources hh (code_double_one P q hp)
    (w.gain j (.double P) hz (by have := code_double P; omega))
    (typeOneData_free w m P.i q hz' hp).1 (typeOneData_free w m P.i q hz' hp).2
    (e.early j P q hz hz' hp)

/-- The statement of a double owner, by the parent's profile. -/
def childP {j : J} (P : D.Doubled j) (hz : Z j = .double P) :
    (p : D.Profile P.i) → Z P.i = p → Settlement (Profile.double P)
  | .single q, hz' =>
    if hp : D.pairedChild P.i then
      .plain (by have := code_double P; omega)
        (w.gain j (.double P) hz (by have := code_double P; omega))
    else .child (childData w m e hh P q hz hz' hp)
  | .empty _, _ => .plain (by have := code_double P; omega)
      (w.gain j (.double P) hz (by have := code_double P; omega))
  | .double _, _ => .plain (by have := code_double P; omega)
      (w.gain j (.double P) hz (by have := code_double P; omega))

/-- The statement of an owner, by its profile. -/
def stmtP (j : J) : (p : D.Profile j) → Z j = p → Settlement p
  | .empty no, hz => .zero ⟨code_empty no, w.zeroNeed j, w.zeroRange j, w.zeroBudget j no hz⟩
  | .single q, hz =>
    if hp : D.pairedChild j then
      .plain (by rw [code_single_paired q hp]) (w.gain j (.single q) hz
        (by rw [code_single_paired q hp]))
    else .single (typeOneData w m j q hz hp).toSingle
  | .double P, hz => childP w m e hh P hz (Z P.i) rfl

/-- The statements of the plan. -/
def statements : Statements Z := fun j => stmtP w m e hh j (Z j) rfl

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
    simp [stmtP, Settlement.negFloor, ZeroSources.raise, code_empty]
  | single q =>
    by_cases hp : D.pairedChild j
    · simp [stmtP, hp, Settlement.negFloor, code_single_paired q hp]
    · simp [stmtP, hp, Settlement.negFloor, code_single q hp, SingleSources.raise,
        TypeOneData.toSingle, typeOneData]
  | double P =>
    have h3 := code_double P
    have n0 : number (Profile.double P).code ≠ 0 := by omega
    have n1 : number (Profile.double P).code ≠ 100 := by omega
    simp only [stmtP, childP_negFloor, n0, n1, ite_false]

theorem statements_negFloor (j : J) :
    (statements w m e hh j).negFloor = w.floor j :=
  stmtP_negFloor w m e hh j (Z j) rfl

/-- The slot sources of the plan's statements are the plan's sources. -/
theorem slotSource_statements : slotSource Z (statements w m e hh) = slotSourceF Z w.floor :=
  slotSource_eq_F Z _ w.floor (statements_negFloor w m e hh)

theorem freeSlots_statements (l : J) : freeSlots Z (statements w m e hh) l = w.src l := by
  funext k c
  unfold freeSlots OwnerPlan.src
  rw [slotSource_statements]

theorem childP_ne_single {j : J} (P : D.Doubled j) (hz : Z j = .double P) (p : D.Profile P.i)
    (hz' : Z P.i = p) (t : SingleSources (Profile.double P)) :
    childP w m e hh P hz p hz' ≠ .single t := by
  cases p with
  | single q =>
    by_cases hp : D.pairedChild P.i
    · simp [childP, hp]
    · simp [childP, hp]
  | empty _ => simp [childP]
  | double _ => simp [childP]

/-- A type-one statement of the plan is the one of `typeOneData`. -/
theorem stmtP_single (j : J) (p : D.Profile j) (hz : Z j = p) (t : SingleSources p)
    (h : stmtP w m e hh j p hz = .single t) :
    ∃ (q : D.SinglePair j) (hq : p = .single q) (hp : ¬ D.pairedChild j),
      HEq t (typeOneData w m j q (hz.trans hq) hp).toSingle := by
  cases p with
  | empty no => simp [stmtP] at h
  | single q =>
    by_cases hp : D.pairedChild j
    · simp [stmtP, hp] at h
    · refine ⟨q, rfl, hp, ?_⟩
      simp only [stmtP, hp, dite_false, Settlement.single.injEq] at h
      exact heq_of_eq h.symm
  | double P => exact absurd h (childP_ne_single w m e hh P hz (Z P.i) rfl t)

omit [Fintype J] in
private theorem typeOne_cast [Fintype J] {j : J} {p : D.Profile j} (q : D.SinglePair j)
    (hq : p = .single q) (t : SingleSources p) (d : TypeOneData (Profile.single q))
    (ht : HEq t d.toSingle) : ∃ d' : TypeOneData p, t = d'.toSingle ∧ d'.X₀ = d.X₀ ∧
      d'.X₁ = d.X₁ := by
  subst hq
  exact ⟨d, eq_of_heq ht, rfl, rfl⟩

theorem childP_child {j : J} (P : D.Doubled j) (hz : Z j = .double P) (p : D.Profile P.i)
    (hz' : Z P.i = p) (q : D.SinglePair P.i) (hq : p = .single q) (hp : ¬ D.pairedChild P.i) :
    childP w m e hh P hz p hz' = .child (childData w m e hh P q hz (hz'.trans hq) hp) := by
  subst hq
  simp [childP, hp]

theorem lowerSources_ext {j : J} {P : D.Doubled j} {q : D.SinglePair P.i}
    {t : SingleSources (Profile.single q)} {a b : LowerSources P q t} (h₀ : a.L₀ = b.L₀)
    (h₁ : a.L₁ = b.L₁) : a = b := by
  cases a
  cases b
  simp only at h₀ h₁
  subst h₀
  subst h₁
  rfl

/-- The plan's statements are built from slot sources. -/
theorem built_statements : BuiltFromSlots Z (statements w m e hh) hh where
  single := by
    intro l t hv
    obtain ⟨q, hq, hp, ht⟩ := stmtP_single w m e hh l (Z l) rfl t hv
    obtain ⟨d, rfl, h₀, h₁⟩ := typeOne_cast q hq t _ ht
    refine ⟨q, d, rfl, ?_, ?_⟩
    · rw [h₀, freeSlots_statements]
      rfl
    · rw [h₁, freeSlots_statements]
      rfl
  child := by
    intro j P hz t hv
    obtain ⟨q, hq, hp, ht⟩ := stmtP_single w m e hh P.i (Z P.i) rfl t hv
    have h₀ : (typeOneData w m P.i q hq hp).X₀ = freeSlots Z (statements w m e hh) P.i q.k q.c := by
      rw [freeSlots_statements]
      rfl
    have h₁ : (typeOneData w m P.i q hq hp).X₁ = freeSlots Z (statements w m e hh) P.i q.i q.b := by
      rw [freeSlots_statements]
      rfl
    refine ⟨q, typeOneData w m P.i q hq hp, h₀, h₁, code_double_one P q hp,
      w.gain j (.double P) hz (by have := code_double P; omega),
      (typeOneData_free w m P.i q hq hp).1, (typeOneData_free w m P.i q hq hp).2,
      e.early j P q hz hq hp, hq, ht, ?_⟩
    have hlow : childLowerP w m hh P q hq hp =
        childLower Z (statements w m e hh) hh P q (typeOneData w m P.i q hq hp) h₀ h₁ := by
      apply lowerSources_ext
      · simp only [childLowerP, lowerOf, childLower, freeSlots_statements]
      · simp only [childLowerP, lowerOf, childLower, freeSlots_statements]
    have hj : statements w m e hh j = stmtP w m e hh j (Z j) rfl := rfl
    rw [hj]
    have key : ∀ (p : D.Profile j) (hzp : Z j = p) (hp' : p = .double P),
        HEq (stmtP w m e hh j p hzp)
          (Settlement.child (childData w m e hh P q (hzp.trans hp') hq hp)) := by
      intro p hzp hp'
      subst hp'
      apply heq_of_eq
      simp only [stmtP]
      exact childP_child w m e hh P hzp (Z P.i) rfl q hq hp
    refine (key (Z j) rfl hz).trans (heq_of_eq ?_)
    simp only [childData, hlow]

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

/-- `EventCover`, stated for the plan. -/
structure EventCoverPlan : Prop where
  single : ∀ (x : Mask A) (s : J → Bool) j i b a, x (D.mark j) = 0 →
    D.Ordinary a → ¬ D.slotRow a → D.mark j = D.value i b+a →
    D.PositiveC x s i b → 1/2 ≤ w.available j x s
  pair : ∀ (x : Mask A) (s : J → Bool) j k i b, x (D.mark j) = 0 →
    x (D.mark k) = 0 → D.mark j = D.mark k + D.value i b →
    D.PositiveC x s i b → 1 ≤ w.available j x s + w.available k x s
  triple : ∀ (x : Mask A) (s : J → Bool) j i k l b c e, x (D.mark j) = 0 →
    i ≠ k → i ≠ l → k ≠ l → D.mark j = D.value i b+(D.value k c+D.value l e) →
    x (D.mark i) = 0 → x (D.mark k) = 0 → x (D.mark l) = 0 →
    Even (pop (decide (s i = b))+pop (decide (s k = c))+pop (decide (s l = e))) →
    1 ≤ w.available j x s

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
  | empty no => simp [stmtP, Settlement.request, code_empty]
  | single q =>
    by_cases hp : D.pairedChild j
    · simp only [stmtP, hp, dite_true, code_single_paired q hp]
      rfl
    · simp [stmtP, hp, Settlement.request, code_single q hp, TypeOneData.toSingle, typeOneData]
  | double P =>
    have h3 := code_double P
    have n0 : number (Profile.double P).code ≠ 0 := by omega
    have n1 : number (Profile.double P).code ≠ 100 := by omega
    simp only [stmtP, childP_request, n0, n1, ite_false]

theorem statements_available (j : J) (x : Mask A) (s : J → Bool) :
    (statements w m e hh j).available x s = w.available j x s := by
  unfold Settlement.available OwnerPlan.available
  rw [show (statements w m e hh j).request x s = w.request j x s from
    stmtP_request w m e hh j (Z j) rfl x s]

/-- The event cover of the plan is the event cover of its statements. -/
theorem eventCover_of_plan (ec : EventCoverPlan w) : EventCover (statements w m e hh) where
  single x s j i b a act ha ns eq pc := by
    rw [statements_available]
    exact ec.single x s j i b a act ha ns eq pc
  pair x s j k i b aj ak eq pc := by
    rw [statements_available, statements_available]
    exact ec.pair x s j k i b aj ak eq pc
  triple x s j i k l b c f act h1 h2 h3 eq ai ak al ev := by
    rw [statements_available]
    exact ec.triple x s j i k l b c f act h1 h2 h3 eq ai ak al ev

include m e hh in
/-- The local allocation of a system from a plan: its per-owner data, the mean bounds of
(donor:means), `early` at the children of type-one parents, and the event cover. -/
theorem localAllocation_of_plan (reg : D.Regular) (ec : EventCoverPlan w) :
    D.LocalAllocation :=
  localAllocation_of_built reg hh Z (statements w m e hh) (built_statements w m e hh)
    (eventCover_of_plan w m e hh ec)

end Cover

end Reservations.Selection.System

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Reservations.Selection.System
open scoped Classical
variable {n : ℕ} {I K E : Type} [Fintype I] {G : Groups n I K} (A : Physical G E)
    [Fintype E] {f : Sides (I := I) (n := n)} {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

/-- `Allocations` on a purchased system from a plan on its ordered system. -/
theorem allocations_of_plan
    (h : o.system.Regular → o.system.Distinct →
      ∃ (Z : o.system.Family) (w : OwnerPlan Z), MeanBounds w ∧ EarlyBounds w ∧
        EventCoverPlan w) :
    A.Allocations o := by
  intro reg hh _ _ _
  obtain ⟨Z, w, m, e, ec⟩ := h reg hh
  exact localAllocation_of_plan w m e hh reg ec

end Reservations.Cover.CycleTree.Physical
