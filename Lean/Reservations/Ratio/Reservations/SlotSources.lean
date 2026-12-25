import Reservations.DonorSources

/-!
# The source bound at a donor slot

Manuscript §"Recovering the surplus at the lower slots" (Draft lines 7460–7501). A source at a
donor slot is a lower bound `E·X` for the slot's final excess above `-d`, capped at one, and
"the decreases about to be made preserve the source bounds since they either keep the negative
entry above `4d` on exempt panels, or decrease a positive entry only". Here the final excess
above `-d` is `surplus`, and the source is computed from the slot's own statement only.

* `donor_below`: both donor slots of a representation lie strictly below its owner.
* `single_rep`: a type-one owner has exactly one representation (from `Distinct`), the one
  recorded in its `SinglePair`.
* `surplus_eq`, `surplus_nonneg`: the surplus is the base excess `booked − floor ≥ 0` plus the
  slot's own change when its owner is active.
* `Settlement.negFloor`, `negFloor_le`: at a negative slot the own change is at least `E·I` at
  type 0, at least `E·(I − [key 33])` at type 1, and nonnegative otherwise.
* `single_key33`: on its own key-33 panel a type-one slot keeps excess at least `E`: the table
  entry is `3/2` (`Exceptions.B`) and the decrease is at most `E`.
* `slotSource`, `slot_bound`: the capped source at negative slots satisfies `E·X ≤ surplus`
  everywhere. It depends on the statement at the slot only through `negFloor`
  (`slotSource_congr`), so donor sources are fixed before any rebate is chosen.
* `freeMin`: minimising over one designation keeps the bound and makes the source independent
  of that designation (`freeMin_coinFree`).
* `support_sources_slot`: `Support.sources` for any statements whose type-one excesses are at
  most the sum of the two donor sources.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- The upper donor of a representation lies strictly below the owner. -/
theorem donor_below {j i k : J} {b c : Bool} (hk : D.ht k < D.ht i)
    (eq : D.mark j = D.value i b + D.value k c) : D.ht i < D.ht j := by
  by_contra h
  have hle : D.ht j ≤ D.ht i := not_lt.mp h
  have h1 : D.test (D.ht i) (D.mark j) = 0 := D.mark_lower j (D.ht i) hle
  have h2 : D.test (D.ht i) (D.value i b) = 1 := (D.top i b).2
  have h3 : D.test (D.ht i) (D.value k c) = 0 := (D.top k c).1 (D.ht i) hk
  rw [eq, map_add, h2, h3, add_zero] at h1
  exact one_ne_zero h1

/-- Slot values with the same owner index and different sides differ (`Distinct`). -/
theorem value_ne (hh : D.Distinct) (k : J) : D.value k true ≠ D.value k false := by
  intro e
  apply hh.nz k
  rw [← D.partner k true, Bool.not_true, e, double_zero]

/-- Two slot values are equal only for the same slot. -/
theorem value_inj (hh : D.Distinct) {k l : J} {c d : Bool} (e : D.value k c = D.value l d) :
    k = l ∧ c = d := by
  have hk : D.ht k = D.ht l := D.unique_top (D.top k c) (e ▸ D.top l d)
  have kl : k = l := D.inj hk
  subst kl
  refine ⟨rfl, ?_⟩
  by_contra ne
  cases c <;> cases d
  · exact ne rfl
  · exact value_ne hh k e.symm
  · exact value_ne hh k e
  · exact ne rfl

/-- The representation of a type-one owner is unique: it is the one in its `SinglePair`. -/
theorem single_rep (hh : D.Distinct) {j : J} (q : D.SinglePair j) {i k : J} {b c : Bool}
    (hk : D.ht k < D.ht i) (eq : D.mark j = D.value i b + D.value k c) :
    i = q.k ∧ b = q.c ∧ k = q.i ∧ c = q.b := by
  have eq' : D.mark j = D.value q.k q.c + D.value q.i q.b := q.pair.trans (add_comm _ _)
  have t1 := D.repr_top b c hk eq
  have t2 := D.repr_top q.c q.b q.earlier eq'
  have hi : i = q.k := D.inj (D.unique_top t1 t2)
  subst hi
  have hb : b = q.c := by
    by_contra ne
    have hb' : b = !q.c := by cases b <;> cases hq : q.c <;> simp_all
    apply q.single
    refine ⟨q.k, k, q.i, b, c, q.b, hk, q.earlier, eq, ?_⟩
    rw [hb', Bool.not_not]
    exact eq'
  subst hb
  have hv : D.value k c = D.value q.i q.b := by
    have := eq.symm.trans eq'
    exact add_left_cancel this
  obtain ⟨h1, h2⟩ := value_inj hh hv
  exact ⟨rfl, rfl, h1, h2⟩


section Slots
variable [Fintype J] (Z : D.Family) (v : Statements Z)

omit [Fintype J] in
/-- At an active owner the floor of either slot is `-d`. -/
theorem active_floor {i : J} {b : Bool} {x : Mask A} {s : J → Bool} (he : x (D.mark i) = 0) :
    D.floorCharge i b x s = -1/6 := by
  simp only [floorCharge,symbol,digit,he,zero_ne_one,ite_false]
  split_ifs <;> norm_num [fundedFloor,floorOf,Signed.Table.d,unit]

/-- The surplus is the base excess plus the slot's own change at an active owner. -/
theorem surplus_eq (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    surplus Z v i b x s = booked Z i b x s - D.floorCharge i b x s +
      (if x (D.mark i) = 0 then (v i).cost b x s else 0) := by
  unfold surplus firm
  by_cases h : x (D.mark i) = 0
  · rw [active_settled Z v 0 i b s h]
    simp only [rawPayment, h, ne_eq, not_true_eq_false, false_and, ite_false, ite_true]
    ring
  · rw [inactive_settled Z v 0 i b s h]
    simp [rawPayment, h]

omit [Fintype J] in
/-- The base excess is nonnegative. -/
theorem base_le (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    D.floorCharge i b x s ≤ booked Z i b x s := (booked_bounds Z i b x s).1

end Slots

/-- A lower bound for the own change of a statement at a negative slot, read from the statement
alone: `E·I` at type 0, `E·(I − [key 33])` at type 1, and `0` otherwise. -/
def Settlement.negFloor [Fintype J] {i : J} {p : D.Profile i} :
    Settlement p → Bool → Draw J A
  | .zero a, b => fun x s => 5/6 * a.raise b (decide (x (D.value i b) = 0)) x s
  | .single a, b => fun x s =>
      5/6 * (a.raise b (decide (x (D.value i b) = 0)) x s - p.event 33 x s)
  | .child _, _ => fun _ _ => 0
  | .plain _ _, _ => fun _ _ => 0

theorem Settlement.negFloor_le [Fintype J] {i : J} {p : D.Profile i} (u : Settlement p)
    {b : Bool} {x : Mask A} {s : J → Bool} (hn : s i ≠ b) :
    u.negFloor b x s ≤ u.cost b x s := by
  have hd : decide (s i = b) = false := by simp [hn]
  unfold Settlement.cost
  rw [hd]
  cases u with
  | zero a => simp [negFloor, Settlement.inc, ZeroSources.shift]
  | single a =>
    have hb := (a.rebateB_limits b (decide (x (D.value i b) = 0)) x s).2.trans (a.rangeB x s).2
    have hc := (a.rebateC_limits b true x s).2.trans (a.rangeC x s).2
    simp only [negFloor, Settlement.inc, SingleSources.inc, Bool.false_eq_true, ite_false]
    split_ifs <;> linarith
  | child a =>
    have := (a.costRange x s).1
    simp only [negFloor, Settlement.inc, ChildSources.shift]
    linarith
  | plain _ _ => simp [negFloor, Settlement.inc]

/-- Two type-one statements with the same `need` and numbers have the same floor: the floor does
not see the rebates. -/
theorem negFloor_single_congr [Fintype J] {i : J} {p : D.Profile i} (a a' : SingleSources p)
    (hn : a.need = a'.need) (hu : a.numbers = a'.numbers) :
    (Settlement.single a).negFloor = (Settlement.single a').negFloor := by
  funext b x s
  simp [Settlement.negFloor, SingleSources.raise, hn, hu]

section Slots
variable [Fintype J] (Z : D.Family) (v : Statements Z)

/-- On its own key-33 panel an active type-one slot that is negative keeps excess at least `E`:
the table entry there is `3/2` (`Exceptions.B`) and the decrease is at most `E`. -/
theorem single_key33 (reg : D.Regular) (hh : D.Distinct) {i : J} (a : SingleSources (Z i))
    (hv : v i = .single a) {b : Bool} {x : Mask A} {s : J → Bool} (hn : s i ≠ b)
    (act : x (D.mark i) = 0) (hk : ((Z i).item x s).key = 33) :
    5/6 ≤ surplus Z v i b x s := by
  have hb' : b = !s i := by cases b <;> cases h : s i <;> simp_all
  have low : number (Z i).code < 330 := by rw [a.layout]; norm_num
  have ex := raw_rules Z 0 i b s act low
  have h33 : booked Z i b x s = 3/2 := by
    have h := ex.B a.layout hk
    simp only [rawPayment, act, ne_eq, not_true_eq_false, false_and, ite_false] at h
    rw [hb']
    exact h
  have hf : D.floorCharge i b x s = -1/6 := active_floor act
  have hc := (v i).negFloor_le (b := b) (x := x) hn
  rw [hv] at hc
  have hr := (a.need_range (decide (x (D.value i b) = 0)) x s).1.trans
    (a.raise_limits reg hh b (decide (x (D.value i b) = 0)) x s).1
  have he : (Z i).event 33 x s = 1 := by simp [Profile.event, hk, ind]
  have hs := surplus_eq Z v i b x s
  rw [ite_eq_left act, hv] at hs
  simp only [Settlement.negFloor, he] at hc
  linarith

/-- The base excess plus the guaranteed own change at a negative slot. -/
def slotFloor (i : J) (b : Bool) (x : Mask A) (s : J → Bool) : ℝ :=
  booked Z i b x s - D.floorCharge i b x s +
    (if x (D.mark i) = 0 then (v i).negFloor b x s else 0)

theorem slotFloor_le {i : J} {b : Bool} {x : Mask A} {s : J → Bool} (hn : s i ≠ b) :
    slotFloor Z v i b x s ≤ surplus Z v i b x s := by
  unfold slotFloor
  rw [surplus_eq]
  by_cases act : x (D.mark i) = 0
  · rw [ite_eq_left act, ite_eq_left act]
    have := (v i).negFloor_le (b := b) (x := x) hn
    linarith
  · rw [ite_eq_right act, ite_eq_right act]

/-- The source at a slot, as a fraction of `E`: zero at a positive slot; at a negative slot,
one on the own key-33 panel of an active type-one owner, and otherwise the floor divided by `E`,
capped at one. -/
def slotSource (i : J) (b : Bool) : Draw J A := fun x s =>
  if s i = b then 0
  else if x (D.mark i) = 0 ∧ number (Z i).code = 100 ∧ ((Z i).item x s).key = 33 then 1
  else min 1 (max 0 (slotFloor Z v i b x s) / (5/6))

theorem slotSource_range (i : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ slotSource Z v i b x s ∧ slotSource Z v i b x s ≤ 1 := by
  unfold slotSource
  split_ifs
  · norm_num
  · norm_num
  · exact ⟨le_min zero_le_one (div_nonneg (le_max_left _ _) (by norm_num)), min_le_left _ _⟩

/-- The source bound: `E·X ≤ surplus` at every slot. -/
theorem slot_bound (reg : D.Regular) (hh : D.Distinct) (i : J) (b : Bool) (x : Mask A)
    (s : J → Bool) : 5/6 * slotSource Z v i b x s ≤ surplus Z v i b x s := by
  have hnn := surplus_nonneg Z v reg hh i b x s
  unfold slotSource
  by_cases hp : s i = b
  · rw [ite_eq_left hp]
    linarith
  rw [ite_eq_right hp]
  by_cases hk : x (D.mark i) = 0 ∧ number (Z i).code = 100 ∧ ((Z i).item x s).key = 33
  · rw [ite_eq_left hk]
    obtain ⟨act, hl, key⟩ := hk
    cases hv : v i with
    | single a =>
      have := single_key33 Z v reg hh a hv hp act key
      linarith
    | zero a =>
      exfalso
      have h := a.layout
      rw [hl] at h
      norm_num at h
    | child a =>
      exfalso
      have h := a.layout
      rw [hl] at h
      norm_num at h
    | plain hi _ =>
      exfalso
      rw [hl] at hi
      norm_num at hi
  rw [ite_eq_right hk]
  have hfl := slotFloor_le Z v hp (x := x)
  have h1 : 5/6 * min 1 (max 0 (slotFloor Z v i b x s) / (5/6)) ≤
      max 0 (slotFloor Z v i b x s) := by
    calc 5/6 * min 1 (max 0 (slotFloor Z v i b x s) / (5/6))
        ≤ 5/6 * (max 0 (slotFloor Z v i b x s) / (5/6)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
      _ = max 0 (slotFloor Z v i b x s) := by ring
  have h2 : max 0 (slotFloor Z v i b x s) ≤ surplus Z v i b x s := max_le hnn hfl
  linarith

/-- The source at a slot depends on the statements only through the floor of the statement at
that slot. -/
theorem slotSource_congr {v' : Statements Z} {i : J} (h : (v i).negFloor = (v' i).negFloor)
    (b : Bool) : slotSource Z v i b = slotSource Z v' i b := by
  funext x s
  simp only [slotSource, slotFloor, h]

end Slots

/-- Minimising over one designation. -/
def freeMin (l : J) (X : Draw J A) : Draw J A := fun x s => min (X x s) (X x (flip l s))

theorem freeMin_coinFree (l : J) (X : Draw J A) : CoinFree l (freeMin l X) := by
  intro x s
  simp only [freeMin, flip_flip]
  exact min_comm _ _

theorem freeMin_le (l : J) (X : Draw J A) (x : Mask A) (s : J → Bool) :
    freeMin l X x s ≤ X x s := min_le_left _ _

theorem freeMin_range (l : J) {X : Draw J A} (h : ∀ x s, 0 ≤ X x s ∧ X x s ≤ 1)
    (x : Mask A) (s : J → Bool) : 0 ≤ freeMin l X x s ∧ freeMin l X x s ≤ 1 :=
  ⟨le_min (h x s).1 (h x (flip l s)).1, (freeMin_le l X x s).trans (h x s).2⟩

theorem freeMin_bound (l : J) {X : Draw J A} {σ : Draw J A} (h : ∀ x s, 5/6 * X x s ≤ σ x s)
    (x : Mask A) (s : J → Bool) : 5/6 * freeMin l X x s ≤ σ x s :=
  (mul_le_mul_of_nonneg_left (freeMin_le l X x s) (by norm_num)).trans (h x s)

/-- A bound at the recorded representation of a type-one owner is a bound at every
representation. -/
theorem built_of_single (hh : D.Distinct) {j : J} (q : D.SinglePair j)
    (src : J → Bool → Draw J A) {f : Draw J A}
    (h : ∀ x s, f x s ≤ src q.k q.c x s + src q.i q.b x s) :
    ∀ (x : Mask A) (s : J → Bool) (i k : J) (b c : Bool), D.ht k < D.ht i →
      D.mark j = D.value i b + D.value k c → f x s ≤ src i b x s + src k c x s := by
  intro x s i k b c hk eq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := single_rep hh q hk eq
  exact h x s

/-- `Support.sources` for any statements whose type-one excesses are at most the sum of the
slot sources of their two donors. -/
theorem support_sources_slot [Fintype J] (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (v : Statements Z)
    (built : ∀ (j : J) (t : SingleSources (Z j)), v j = .single t →
      ∀ (x : Mask A) (s : J → Bool) (i k : J) (b c : Bool),
      x (D.mark j) = 0 → D.ht k < D.ht i → D.mark j = D.value i b + D.value k c →
      t.excessC x s + t.excessB x s ≤ slotSource Z v i b x s + slotSource Z v k c x s) :
    ∀ (j : J) (t : SingleSources (Z j)), v j = .single t →
      ∀ (x : Mask A) (s : J → Bool) (i k : J) (b c : Bool),
      x (D.mark j) = 0 → D.ht k < D.ht i →
      D.mark j = D.value i b + D.value k c →
      5/6*(t.excessC x s+t.excessB x s) ≤ surplus Z v i b x s + surplus Z v k c x s :=
  support_sources Z v (slotSource Z v) (fun i b x s => slot_bound Z v reg hh i b x s) built


section Pairing
variable [Fintype J] (Z : D.Family) (v : Statements Z)

/-- The slot sources minimised over the designation of `l`. -/
def freeSlots (l : J) : J → Bool → Draw J A := fun k c => freeMin l (slotSource Z v k c)

theorem freeSlots_range (l k : J) (c : Bool) (x : Mask A) (s : J → Bool) :
    0 ≤ freeSlots Z v l k c x s ∧ freeSlots Z v l k c x s ≤ 1 :=
  freeMin_range l (slotSource_range Z v k c) x s

theorem freeSlots_bound (reg : D.Regular) (hh : D.Distinct) (l k : J) (c : Bool) (x : Mask A)
    (s : J → Bool) : 5/6 * freeSlots Z v l k c x s ≤ surplus Z v k c x s :=
  freeMin_bound l (fun x s => slot_bound Z v reg hh k c x s) x s

/-- The type-one data of an owner whose two sources are the slot sources of its donors,
minimised over its own designation. Only the counts and the two mean bounds of (donor:means)
remain as inputs. -/
def typeOneOf (l : J) (q : D.SinglePair l) {p : D.Profile l} (numbers : Totals)
    (layout : number p.code = 100)
    (loss : D.collapse l ≤ (p.rates.c:ℝ)-numbers.τ/(4*16384*T))
    (gain : (p.rates.g:ℝ)+numbers.e/(4*16384*T) ≤ D.gain l)
    (need : Bool → Draw J A)
    (need_range : ∀ C x s, 0 ≤ need C x s ∧ need C x s ≤ p.eligible x s)
    (budget : ∀ b C, D.stageMean l b C false (need C) ≤ numbers.refill C)
    (meanC : ∀ b C, numbers.takeC ≤ D.stageMean l b C (!C)
      (panelExcess p 55 (freeSlots Z v l q.k q.c) (freeSlots Z v l q.i q.b)))
    (meanB : ∀ b C, numbers.takeB ≤ D.stageMean l b C false
      (panelExcess p 33 (freeSlots Z v l q.k q.c) (freeSlots Z v l q.i q.b))) :
    TypeOneData p where
  numbers := numbers
  layout := layout
  loss := loss
  gain := gain
  need := need
  need_range := need_range
  budget := budget
  X₀ := freeSlots Z v l q.k q.c
  X₁ := freeSlots Z v l q.i q.b
  nn₀ := fun x s => (freeSlots_range Z v l q.k q.c x s).1
  nn₁ := fun x s => (freeSlots_range Z v l q.i q.b x s).1
  meanC := meanC
  meanB := meanB

/-- The type-one excesses built from the donors' slot sources are dominated by the slot sources
at every representation of the owner. -/
theorem built_typeOne (hh : D.Distinct) {l : J} (q : D.SinglePair l) {p : D.Profile l}
    (d : TypeOneData p) (h₀ : d.X₀ = freeSlots Z v l q.k q.c)
    (h₁ : d.X₁ = freeSlots Z v l q.i q.b) :
    ∀ (x : Mask A) (s : J → Bool) (i k : J) (b c : Bool), D.ht k < D.ht i →
      D.mark l = D.value i b + D.value k c →
      d.toSingle.excessC x s + d.toSingle.excessB x s ≤
        slotSource Z v i b x s + slotSource Z v k c x s := by
  apply built_of_single hh q (slotSource Z v)
  intro x s
  have h := built_of_data d (fun k c => freeSlots Z v l k c) h₀ h₁ x s
  have e₀ := freeMin_le l (slotSource Z v q.k q.c) x s
  have e₁ := freeMin_le l (slotSource Z v q.i q.b) x s
  change _ ≤ freeMin l (slotSource Z v q.k q.c) x s + freeMin l (slotSource Z v q.i q.b) x s at h
  linarith

/-- `Support.sources` for statements whose type-one entries are all built from the donors' slot
sources. -/
theorem support_sources_built (reg : D.Regular) (hh : D.Distinct)
    (built : ∀ (l : J) (t : SingleSources (Z l)), v l = .single t →
      ∃ (q : D.SinglePair l) (d : TypeOneData (Z l)), t = d.toSingle ∧
        d.X₀ = freeSlots Z v l q.k q.c ∧ d.X₁ = freeSlots Z v l q.i q.b) :
    ∀ (j : J) (t : SingleSources (Z j)), v j = .single t →
      ∀ (x : Mask A) (s : J → Bool) (i k : J) (b c : Bool),
      x (D.mark j) = 0 → D.ht k < D.ht i →
      D.mark j = D.value i b + D.value k c →
      5/6*(t.excessC x s+t.excessB x s) ≤ surplus Z v i b x s + surplus Z v k c x s := by
  apply support_sources_slot reg hh Z v
  intro j t hv x s i k b c _ hk eq
  obtain ⟨q, d, rfl, h₀, h₁⟩ := built j t hv
  exact built_typeOne Z v hh q d h₀ h₁ x s i k b c hk eq

/-- The source at the lower slot paired with parent slot `e` of a double owner. -/
def pairedSrc {j : J} (P : D.Doubled j) (X : J → Bool → Draw J A) (e : Bool) : Draw J A :=
  if e = P.d then X P.k P.b else X P.l P.c

omit [Fintype J] in
/-- The lower slot of a representation of a double owner is the one paired with its parent
slot. -/
theorem double_paired (hh : D.Distinct) {j : J} (P : D.Doubled j) {k : J} {b c : Bool}
    (eq : D.mark j = D.value P.i b + D.value k c) :
    (b = P.d → k = P.k ∧ c = P.b) ∧ (b ≠ P.d → k = P.l ∧ c = P.c) := by
  constructor
  · intro hb
    subst hb
    exact value_inj hh (add_left_cancel (eq.symm.trans P.left))
  · intro hb
    have hb' : b = !P.d := by cases b <;> cases h : P.d <;> simp_all
    subst hb'
    exact value_inj hh (add_left_cancel (eq.symm.trans P.right))

omit [Fintype J] in
/-- The two lower slots of a double owner with a type-one parent are the parent's donors:
the slot paired with `P.d` is the lower donor and the other one the upper donor. -/
theorem double_donors {j : J} (hh : D.Distinct) (P : D.Doubled j) (q : D.SinglePair P.i) :
    P.l = q.k ∧ P.c = q.c ∧ P.k = q.i ∧ P.b = q.b := by
  have ho := P.order
  rw [ite_eq_right q.single] at ho
  exact single_rep hh q ho (P.parent.trans (add_comm _ _))

/-- Five sixths of the selected paired source is at most the surplus of the child's lower slot
in any representation whose parent slot is not the parent's designation. This is the
`5/6·sel ≤ surplus` condition of `key33_bound` and `key55_bound`. -/
theorem paired_sel_bound (reg : D.Regular) (hh : D.Distinct) {j : J} (P : D.Doubled j)
    {x : Mask A} {s : J → Bool} {k : J} {b c : Bool}
    (eq : D.mark j = D.value P.i b + D.value k c) (hn : s P.i ≠ b) :
    5/6 * lowerSel P.i (pairedSrc P (freeSlots Z v P.i) true)
      (pairedSrc P (freeSlots Z v P.i) false) x s ≤ surplus Z v k c x s := by
  have key : lowerSel P.i (pairedSrc P (freeSlots Z v P.i) true)
      (pairedSrc P (freeSlots Z v P.i) false) x s = pairedSrc P (freeSlots Z v P.i) b x s := by
    unfold lowerSel
    cases hs : s P.i <;> cases b <;> simp_all
  rw [key]
  obtain ⟨h1, h2⟩ := double_paired hh P eq
  unfold pairedSrc
  by_cases hd : b = P.d
  · rw [ite_eq_left hd]
    obtain ⟨rfl, rfl⟩ := h1 hd
    exact freeSlots_bound Z v reg hh P.i _ _ x s
  · rw [ite_eq_right hd]
    obtain ⟨rfl, rfl⟩ := h2 hd
    exact freeSlots_bound Z v reg hh P.i _ _ x s

theorem pairedSrc_sum {j : J} (hh : D.Distinct) (P : D.Doubled j) (q : D.SinglePair P.i)
    (x : Mask A) (s : J → Bool) :
    pairedSrc P (freeSlots Z v P.i) true x s + pairedSrc P (freeSlots Z v P.i) false x s =
      freeSlots Z v P.i q.k q.c x s + freeSlots Z v P.i q.i q.b x s := by
  obtain ⟨hl, hc, hk, hb⟩ := double_donors hh P q
  unfold pairedSrc
  cases hd : P.d
  · simp only [Bool.true_eq_false, ite_true, ite_false, hl, hc, hk, hb]
  · simp only [Bool.false_eq_true, ite_true, ite_false, hl, hc, hk, hb]
    ring

/-- The lower sources of a child of a type-one parent built from the donors' slot sources: the
parent's two sources, in the order fixed by the child's pairing. -/
def childLower (hh : D.Distinct) {j : J} (P : D.Doubled j) (q : D.SinglePair P.i)
    (d : TypeOneData (Profile.single q)) (h₀ : d.X₀ = freeSlots Z v P.i q.k q.c)
    (h₁ : d.X₁ = freeSlots Z v P.i q.i q.b) : LowerSources P q d.toSingle where
  L₀ := pairedSrc P (freeSlots Z v P.i) true
  L₁ := pairedSrc P (freeSlots Z v P.i) false
  nn₀ := by
    intro x s
    unfold pairedSrc
    split
    · exact (freeSlots_range Z v _ _ _ x s).1
    · exact (freeSlots_range Z v _ _ _ x s).1
  nn₁ := by
    intro x s
    unfold pairedSrc
    split
    · exact (freeSlots_range Z v _ _ _ x s).1
    · exact (freeSlots_range Z v _ _ _ x s).1
  free₀ := by
    unfold pairedSrc
    split
    · exact freeMin_coinFree _ _
    · exact freeMin_coinFree _ _
  free₁ := by
    unfold pairedSrc
    split
    · exact freeMin_coinFree _ _
    · exact freeMin_coinFree _ _
  sumB := by
    intro x s _
    have hr := (d.toSingle.rebateB_limits false false x s).2
    have hs := panelExcess_le_sum (Profile.single q) d.nn₀ d.nn₁ x s
    have h55 := (panelExcess_range (Profile.single q) 55 d.nn₀ d.nn₁ x s).1
    change d.toSingle.rebateB false false x s ≤ panelExcess (Profile.single q) 33 d.X₀ d.X₁ x s
      at hr
    have hsum := pairedSrc_sum Z v hh P q x s
    rw [h₀, h₁] at hs h55 hr
    linarith
  sumC := by
    intro x s _
    have hr := (d.toSingle.rebateC_limits false true x s).2
    have hs := panelExcess_le_sum (Profile.single q) d.nn₀ d.nn₁ x s
    have h33 := (panelExcess_range (Profile.single q) 33 d.nn₀ d.nn₁ x s).1
    change d.toSingle.rebateC false true x s ≤ panelExcess (Profile.single q) 55 d.X₀ d.X₁ x s
      at hr
    have hsum := pairedSrc_sum Z v hh P q x s
    rw [h₀, h₁] at hs h33 hr
    linarith

/-- The exceptional B inequality at a child built from `childLower`, with the actual surplus of
the paired lower slot (the `Support.child` inequality in the form of `ChildKeys`). -/
theorem child_key33 (reg : D.Regular) (hh : D.Distinct) {j : J} (P : D.Doubled j)
    (q : D.SinglePair P.i) (d : TypeOneData (Profile.single q))
    (h₀ : d.X₀ = freeSlots Z v P.i q.k q.c) (h₁ : d.X₁ = freeSlots Z v P.i q.i q.b)
    (layout : number (Profile.double P).code / 10 = 31)
    (gain : ((Profile.double P).rates.g : ℝ) ≤ D.gain j)
    (freeB : CoinFree P.i d.toSingle.excessB) (freeC : CoinFree P.i d.toSingle.excessC)
    (early : D.early j d.toSingle.excessB) {x : Mask A} {s : J → Bool} {k : J} {b c : Bool}
    (act : x (D.mark j) = 0) (eq : D.mark j = D.value P.i b + D.value k c) (hn : s P.i ≠ b)
    (key : ((Profile.single q).item x s).key = 33) :
    5/6 * d.toSingle.rebateB b false x s ≤
      (Settlement.child ((childLower Z v hh P q d h₀ h₁).childSources hh layout gain freeB freeC
        early)).payment x s + surplus Z v k c x s :=
  (childLower Z v hh P q d h₀ h₁).key33_bound hh layout gain freeB freeC early act key
    (paired_sel_bound Z v reg hh P eq hn)

/-- The exceptional C inequality at a child built from `childLower` (the `Support.rebate`
inequality in the form of `ChildKeys`). -/
theorem child_key55 (reg : D.Regular) (hh : D.Distinct) {j : J} (P : D.Doubled j)
    (q : D.SinglePair P.i) (d : TypeOneData (Profile.single q))
    (h₀ : d.X₀ = freeSlots Z v P.i q.k q.c) (h₁ : d.X₁ = freeSlots Z v P.i q.i q.b)
    (layout : number (Profile.double P).code / 10 = 31)
    (gain : ((Profile.double P).rates.g : ℝ) ≤ D.gain j)
    (freeB : CoinFree P.i d.toSingle.excessB) (freeC : CoinFree P.i d.toSingle.excessC)
    (early : D.early j d.toSingle.excessB) {x : Mask A} {s : J → Bool} {k : J} {b c : Bool}
    (act : x (D.mark j) = 0) (eq : D.mark j = D.value P.i b + D.value k c) (hn : s P.i ≠ b)
    (key : ((Profile.single q).item x s).key = 55) :
    5/6 * (d.toSingle.rebateC b true x s - 1) ≤
      (Settlement.child ((childLower Z v hh P q d h₀ h₁).childSources hh layout gain freeB freeC
        early)).payment x s + surplus Z v k c x s :=
  (childLower Z v hh P q d h₀ h₁).key55_bound hh layout gain freeB freeC early act key
    (paired_sel_bound Z v reg hh P eq hn)

end Pairing


section Floors
variable [Fintype J] (Z : D.Family)

/-- The slot floor from floors given in advance. -/
def slotFloorF (fl : J → Bool → Draw J A) (i : J) (b : Bool) (x : Mask A) (s : J → Bool) : ℝ :=
  booked Z i b x s - D.floorCharge i b x s + (if x (D.mark i) = 0 then fl i b x s else 0)

/-- The slot source from floors given in advance. -/
def slotSourceF (fl : J → Bool → Draw J A) (i : J) (b : Bool) : Draw J A := fun x s =>
  if s i = b then 0
  else if x (D.mark i) = 0 ∧ number (Z i).code = 100 ∧ ((Z i).item x s).key = 33 then 1
  else min 1 (max 0 (slotFloorF Z fl i b x s) / (5/6))

/-- No recursive evaluation is needed: once the floors of all statements are fixed (they depend
only on the `need` functions and numbers, `negFloor_single_congr`), the slot sources are fixed,
before any source or rebate of a statement is chosen. -/
theorem slotSource_eq_F (v : Statements Z) (fl : J → Bool → Draw J A)
    (h : ∀ i, (v i).negFloor = fl i) : slotSource Z v = slotSourceF Z fl := by
  funext i b x s
  simp only [slotSource, slotSourceF, slotFloor, slotFloorF, h]

end Floors


section Means
variable [Fintype J] (Z : D.Family) (v : Statements Z)

omit [Fintype J] in
theorem clipSum_mono {X₀ X₁ Y₀ Y₁ : Draw J A} (h₀ : ∀ x s, X₀ x s ≤ Y₀ x s)
    (h₁ : ∀ x s, X₁ x s ≤ Y₁ x s) (x : Mask A) (s : J → Bool) :
    clipSum X₀ X₁ x s ≤ clipSum Y₀ Y₁ x s :=
  min_le_min le_rfl (add_le_add (h₀ x s) (h₁ x s))

omit [Fintype J] in
theorem panelExcess_mono {j : J} (p : D.Profile j) (k : ℕ) {X₀ X₁ Y₀ Y₁ : Draw J A}
    (h₀ : ∀ x s, X₀ x s ≤ Y₀ x s) (h₁ : ∀ x s, X₁ x s ≤ Y₁ x s) (x : Mask A) (s : J → Bool) :
    panelExcess p k X₀ X₁ x s ≤ panelExcess p k Y₀ Y₁ x s :=
  mul_le_mul_of_nonneg_left (clipSum_mono h₀ h₁ x s) (ind_nonneg _)

/-- The mean bounds of (donor:means) transfer from any pointwise smaller sources: it suffices
to prove them for the manuscript's minimised source formulas. -/
theorem means_of_lower {j : J} (p : D.Profile j) (k : ℕ) (b C pos : Bool) {t : ℝ}
    {X₀ X₁ Y₀ Y₁ : Draw J A} (h₀ : ∀ x s, X₀ x s ≤ Y₀ x s) (h₁ : ∀ x s, X₁ x s ≤ Y₁ x s)
    (h : t ≤ D.stageMean j b C pos (panelExcess p k X₀ X₁)) :
    t ≤ D.stageMean j b C pos (panelExcess p k Y₀ Y₁) :=
  h.trans (D.stage_mono j b C pos (panelExcess_mono p k h₀ h₁))

/-- A capped lower bound whose `E`-multiple is at most the slot floor at negative slots, and
which vanishes at positive slots, lies below the slot source. -/
theorem le_slotSource {X : Draw J A} {i : J} {b : Bool}
    (pos : ∀ x s, s i = b → X x s ≤ 0) (one : ∀ x s, X x s ≤ 1)
    (floor : ∀ x s, s i ≠ b → 5/6 * X x s ≤ slotFloor Z v i b x s)
    (x : Mask A) (s : J → Bool) : X x s ≤ slotSource Z v i b x s := by
  unfold slotSource
  by_cases hp : s i = b
  · rw [ite_eq_left hp]
    exact pos x s hp
  rw [ite_eq_right hp]
  split_ifs
  · exact one x s
  · refine le_min (one x s) ?_
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 5/6)]
    have := floor x s hp
    have := le_max_right 0 (slotFloor Z v i b x s)
    linarith

/-- A lower bound below the slot source that does not depend on the designation of `l` lies
below the minimised slot source. -/
theorem le_freeSlots {X : Draw J A} {l i : J} {b : Bool} (free : CoinFree l X)
    (h : ∀ x s, X x s ≤ slotSource Z v i b x s) (x : Mask A) (s : J → Bool) :
    X x s ≤ freeSlots Z v l i b x s := by
  unfold freeSlots freeMin
  refine le_min (h x s) ?_
  rw [← free x s]
  exact h x (flip l s)

end Means


section Assembly
variable [Fintype J] (Z : D.Family) (v : Statements Z)

/-- How the statements use the slot sources: every type-one statement takes its two sources
from the slot sources of its donors (`typeOneOf`), and every child of a type-one parent uses the
parent's sources as its lower sources (`childLower`). Everything else in the statements (counts,
means, gains, the `need` functions) is free. -/
structure BuiltFromSlots (hh : D.Distinct) : Prop where
  single : ∀ (l : J) (t : SingleSources (Z l)), v l = .single t →
    ∃ (q : D.SinglePair l) (d : TypeOneData (Z l)), t = d.toSingle ∧
      d.X₀ = freeSlots Z v l q.k q.c ∧ d.X₁ = freeSlots Z v l q.i q.b
  child : ∀ (j : J) (P : D.Doubled j), Z j = .double P →
    ∀ (t : SingleSources (Z P.i)), v P.i = .single t →
    ∃ (q : D.SinglePair P.i) (d : TypeOneData (Profile.single q))
      (h₀ : d.X₀ = freeSlots Z v P.i q.k q.c) (h₁ : d.X₁ = freeSlots Z v P.i q.i q.b)
      (layout : number (Profile.double P).code / 10 = 31)
      (gain : ((Profile.double P).rates.g : ℝ) ≤ D.gain j)
      (freeB : CoinFree P.i d.toSingle.excessB) (freeC : CoinFree P.i d.toSingle.excessC)
      (early : D.early j d.toSingle.excessB),
      Z P.i = Profile.single q ∧ HEq t d.toSingle ∧
      HEq (v j) (Settlement.child ((childLower Z v hh P q d h₀ h₁).childSources hh layout gain
        freeB freeC early))

omit [Fintype J] in
private theorem heq_settlement [Fintype J] {j : J} {p p' : D.Profile j} (hp : p = p')
    {u : Settlement p} {u' : Settlement p'} (hu : HEq u u') (x : Mask A) (s : J → Bool) :
    u.payment x s = u'.payment x s := by
  subst hp
  rw [eq_of_heq hu]

omit [Fintype J] in
private theorem heq_single [Fintype J] {j : J} {p p' : D.Profile j} (hp : p = p')
    {t : SingleSources p} {t' : SingleSources p'} (ht : HEq t t') (b C : Bool) (x : Mask A)
    (s : J → Bool) :
    t.rebateB b C x s = t'.rebateB b C x s ∧ t.rebateC b C x s = t'.rebateC b C x s ∧
      (p.item x s).key = (p'.item x s).key := by
  subst hp
  rw [eq_of_heq ht]
  exact ⟨rfl, rfl, rfl⟩

/-- All three fields of `Support` hold for statements built from slot sources. -/
theorem support_of_built (reg : D.Regular) (hh : D.Distinct) (h : BuiltFromSlots Z v hh) :
    Support Z v where
  sources := support_sources_built Z v reg hh h.single
  child := by
    intro j P hz t hv x s k b c act eq hn cov key
    show 5/6 * t.rebateB b false x s ≤ (v j).payment x s + surplus Z v k c x s
    obtain ⟨q, d, h₀, h₁, layout, gain, freeB, freeC, early, hzi, ht, hvj⟩ :=
      h.child j P hz t hv
    obtain ⟨eB, -, eK⟩ := heq_single hzi ht b false x s
    have hpay := heq_settlement hz hvj x s
    have hk : ((Profile.single q).item x s).key = 33 := eK ▸ key
    have := child_key33 Z v reg hh P q d h₀ h₁ layout gain freeB freeC early act eq hn hk
    rw [eB, hpay]
    exact this
  rebate := by
    intro j P hz t hv x s k b c act eq hn cov key
    show 5/6 * (t.rebateC b true x s - 1) ≤ (v j).payment x s + surplus Z v k c x s
    obtain ⟨q, d, h₀, h₁, layout, gain, freeB, freeC, early, hzi, ht, hvj⟩ :=
      h.child j P hz t hv
    obtain ⟨-, eC, eK⟩ := heq_single hzi ht b true x s
    have hpay := heq_settlement hz hvj x s
    have hk : ((Profile.single q).item x s).key = 55 := eK ▸ key
    have := child_key55 Z v reg hh P q d h₀ h₁ layout gain freeB freeC early act eq hn hk
    rw [eC, hpay]
    exact this

end Assembly


/-- `PairSupport` for statements built from slot sources. -/
theorem pairSupport_of_built [Fintype J] (Z : D.Family) (v : Statements Z) (reg : D.Regular)
    (hh : D.Distinct) (h : BuiltFromSlots Z v hh) : PairSupport Z v :=
  (support_of_built Z v reg hh h).pair reg hh


section Free
variable [Fintype J]

omit [Fintype J] in
/-- The panel key of a type-one owner reads only the symbols of its two donors. -/
theorem single_key {l : J} (q : D.SinglePair l) (x : Mask A) (s : J → Bool) :
    ((Profile.single q).item x s).key = 10 * D.symbol x s q.i q.b + D.symbol x s q.k q.c :=
  ((Profile.single q).transition x s).1

omit [Fintype J] in
/-- So it does not depend on the designation of any other owner, in particular its own. -/
theorem single_key_free {l : J} (q : D.SinglePair l) {m : J} (hi : m ≠ q.i) (hk : m ≠ q.k)
    (x : Mask A) (s : J → Bool) :
    ((Profile.single q).item x (flip m s)).key = ((Profile.single q).item x s).key := by
  rw [single_key, single_key]
  simp [System.symbol, flip, Ne.symm hi, Ne.symm hk]

omit [Fintype J] in
theorem panelExcess_free {l : J} (q : D.SinglePair l) (k : ℕ) {X₀ X₁ : Draw J A} {m : J}
    (hi : m ≠ q.i) (hk : m ≠ q.k) (f₀ : CoinFree m X₀) (f₁ : CoinFree m X₁) :
    CoinFree m (panelExcess (Profile.single q) k X₀ X₁) := by
  intro x s
  simp only [panelExcess, Profile.event, clipSum, single_key_free q hi hk x s, f₀ x s, f₁ x s]

/-- The excesses of a type-one statement built from slot sources minimised over its own
designation do not depend on that designation: this is `freeB` and `freeC` of the child
construction. -/
theorem typeOne_free (Z : D.Family) (v : Statements Z) {l : J} (q : D.SinglePair l)
    (d : TypeOneData (Profile.single q)) (h₀ : d.X₀ = freeSlots Z v l q.k q.c)
    (h₁ : d.X₁ = freeSlots Z v l q.i q.b) :
    CoinFree l d.toSingle.excessB ∧ CoinFree l d.toSingle.excessC := by
  have hi : l ≠ q.i := by
    intro e
    have hlt : D.ht q.i < D.ht l := q.earlier.trans q.below
    rw [← e] at hlt
    exact lt_irrefl _ hlt
  have hk : l ≠ q.k := by
    intro e
    have hlt : D.ht q.k < D.ht l := q.below
    rw [← e] at hlt
    exact lt_irrefl _ hlt
  have f₀ : CoinFree l d.X₀ := h₀ ▸ freeMin_coinFree l _
  have f₁ : CoinFree l d.X₁ := h₁ ▸ freeMin_coinFree l _
  exact ⟨panelExcess_free q 33 hi hk f₀ f₁, panelExcess_free q 55 hi hk f₀ f₁⟩

end Free


/-- The local allocation of a system follows from statements built from slot sources that cover
the events. What remains for the allocation route is exactly the statement data inside
`BuiltFromSlots` (counts, `need` functions with budgets, gains, the means of (donor:means), the
`early` condition at children) and `EventCover`. -/
theorem localAllocation_of_built [Fintype J] (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (v : Statements Z) (h : BuiltFromSlots Z v hh) (ec : EventCover v) : D.LocalAllocation :=
  ⟨Z, v, pairSupport_of_built Z v reg hh h, ec⟩

end Reservations.Selection.System
