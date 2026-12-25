import Reservations.RawLink

/-!
# The raw-bits link for doubly represented donors (layouts `31x`, `32x`, `33x`)

As `RawLink.lean` for single donors. The script's raw bits of a double panel are `z + 2w + 4g + 8d`:
the bits of the two lower slots and the marks of their owners, i.e. four of the six fresh rows of
`doubleRows` (`rawBitsD`). The kernel checks the class sums over all row values and coins against
the sample lists bit class by bit class (`classD_…`), and `rawLinkD`, `rawCountD`,
`rawLinkD_samples` give the semantic sums for any own datum and any test on these bits.
-/

noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table LocalBits
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-- The raw panel bits `z + 2w + 4g + 8d` of a double readout's rows. -/
def rawBitsD (v : Option (Option (Fin 4)) → F) : ℕ :=
  (v (some (some 0))).val + 2 * (v (some (some 2))).val + 4 * (v (some (some 1))).val +
    8 * (v (some (some 3))).val

theorem rawBitsD_lt (v : Option (Option (Fin 4)) → F) : rawBitsD v < 16 := by
  have h0 := (v (some (some 0))).isLt
  have h1 := (v (some (some 1))).isLt
  have h2 := (v (some (some 2))).isLt
  have h3 := (v (some (some 3))).isLt
  unfold rawBitsD
  change (v (some (some 0))).val < 2 at h0
  change (v (some (some 1))).val < 2 at h1
  change (v (some (some 2))).val < 2 at h2
  change (v (some (some 3))).val < 2 at h3
  omega

def classSumD (L : Layout) (u : Data) (c : ℕ) : Int :=
  ∑ v : Option (Option (Fin 4)) → F, ∑ t : Fin 4 → Bool,
    if (encode (doubleRead v t)).1 = u ∧ rawBitsD v = c then clipC L (doubleRead v t) else 0

def classCountD (u : Data) (c : ℕ) : Int :=
  ∑ v : Option (Option (Fin 4)) → F, ∑ t : Fin 4 → Bool,
    if (encode (doubleRead v t)).1 = u ∧ rawBitsD v = c then 1 else 0

def classOKD (L : Layout) (st : ℕ) (t : Bool) (S : List DonorPanels.Sample) : Bool :=
  S.all (fun e => e.1 < 16) &&
  (List.range 16).all fun c =>
    classSumD L (activeDatum st t) c ==
      DonorPanels.total (S.filter (fun e => e.1 == c)) (fun e => DonorPanels.clip e.2.2) &&
    classCountD (activeDatum st t) c == ((S.filter (fun e => e.1 == c)).length : Int)

theorem classD_310c0 : classOKD .l310 2 false DonorPanels.S310c0 = true := by
  decide +kernel

theorem classD_310c1 : classOKD .l310 2 true DonorPanels.S310c1 = true := by
  decide +kernel

theorem classD_310b0 : classOKD .l310 1 false DonorPanels.S310b0 = true := by
  decide +kernel

theorem classD_310b1 : classOKD .l310 1 true DonorPanels.S310b1 = true := by
  decide +kernel

theorem classD_311c0 : classOKD .l311 2 false DonorPanels.S311c0 = true := by
  decide +kernel

theorem classD_311c1 : classOKD .l311 2 true DonorPanels.S311c1 = true := by
  decide +kernel

theorem classD_311b0 : classOKD .l311 1 false DonorPanels.S311b0 = true := by
  decide +kernel

theorem classD_311b1 : classOKD .l311 1 true DonorPanels.S311b1 = true := by
  decide +kernel

theorem classD_320c0 : classOKD .l320 2 false DonorPanels.S320c0 = true := by
  decide +kernel

theorem classD_320c1 : classOKD .l320 2 true DonorPanels.S320c1 = true := by
  decide +kernel

theorem classD_320b0 : classOKD .l320 1 false DonorPanels.S320b0 = true := by
  decide +kernel

theorem classD_320b1 : classOKD .l320 1 true DonorPanels.S320b1 = true := by
  decide +kernel

theorem classD_321c0 : classOKD .l321 2 false DonorPanels.S321c0 = true := by
  decide +kernel

theorem classD_321c1 : classOKD .l321 2 true DonorPanels.S321c1 = true := by
  decide +kernel

theorem classD_321b0 : classOKD .l321 1 false DonorPanels.S321b0 = true := by
  decide +kernel

theorem classD_321b1 : classOKD .l321 1 true DonorPanels.S321b1 = true := by
  decide +kernel

theorem classD_330c0 : classOKD .l330 2 false DonorPanels.S330c0 = true := by
  decide +kernel

theorem classD_330c1 : classOKD .l330 2 true DonorPanels.S330c1 = true := by
  decide +kernel

theorem classD_330b0 : classOKD .l330 1 false DonorPanels.S330b0 = true := by
  decide +kernel

theorem classD_330b1 : classOKD .l330 1 true DonorPanels.S330b1 = true := by
  decide +kernel

theorem classD_331c0 : classOKD .l331 2 false DonorPanels.S331c0 = true := by
  decide +kernel

theorem classD_331c1 : classOKD .l331 2 true DonorPanels.S331c1 = true := by
  decide +kernel

theorem classD_331b0 : classOKD .l331 1 false DonorPanels.S331b0 = true := by
  decide +kernel

theorem classD_331b1 : classOKD .l331 1 true DonorPanels.S331b1 = true := by
  decide +kernel

theorem sum_split_class16 {α : Type} [Fintype α] (f : α → ℕ) (hf : ∀ a, f a < 16) (P : α → Prop)
    [DecidablePred P] (T : ℕ → Bool) (h : α → ℝ) :
    (∑ a, if P a ∧ T (f a) = true then h a else 0) =
      ∑ c ∈ (range 16).filter (fun c => T c = true), ∑ a, if P a ∧ f a = c then h a else 0 := by
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases hP : P a
  · simp only [hP, true_and]
    rw [Finset.sum_ite_eq]
    simp [hf a]
  · simp [hP]

theorem total_filter_split16 (S : List DonorPanels.Sample) (hS : ∀ e ∈ S, e.1 < 16) (T : ℕ → Bool)
    (f : DonorPanels.Sample → Int) :
    DonorPanels.total (S.filter (fun e => T e.1)) f =
      ∑ c ∈ (range 16).filter (fun c => T c = true),
        DonorPanels.total (S.filter (fun e => e.1 == c)) f := by
  induction S with
  | nil => simp [DonorPanels.total]
  | cons e rest ih =>
    have he := hS e (by simp)
    have ih' := ih (fun x hx => hS x (by simp [hx]))
    have hsplit : ∀ c, DonorPanels.total ((e :: rest).filter (fun x => x.1 == c)) f =
        (if e.1 = c then f e else 0) + DonorPanels.total (rest.filter (fun x => x.1 == c)) f := by
      intro c
      by_cases h : e.1 = c
      · simp [DonorPanels.total, h]
      · simp [DonorPanels.total, h]
    simp only [hsplit, sum_add_distrib, ← ih']
    rw [Finset.sum_ite_eq]
    by_cases hT : T e.1 = true
    · simp [DonorPanels.total, hT, he]
    · simp [DonorPanels.total, hT]

theorem length_filter_split16 (S : List DonorPanels.Sample) (hS : ∀ e ∈ S, e.1 < 16) (T : ℕ → Bool) :
    ((S.filter (fun e => T e.1)).length : Int) =
      ∑ c ∈ (range 16).filter (fun c => T c = true), ((S.filter (fun e => e.1 == c)).length : Int) := by
  have h := total_filter_split16 S hS T (fun _ => 1)
  have e1 : ∀ xs : List DonorPanels.Sample, DonorPanels.total xs (fun _ => 1) = (xs.length : Int) := by
    intro xs
    induction xs with
    | nil => simp [DonorPanels.total]
    | cons x xs ih => simp [DonorPanels.total] at ih ⊢; omega
  simp only [e1] at h
  exact h

/-- The coin relabelling `t ↦ (t = β)` on four coins. -/
def flipBy4 (β : Fin 4 → Bool) : (Fin 4 → Bool) ≃ (Fin 4 → Bool) where
  toFun t := fun v => decide (t v = β v)
  invFun t := fun v => decide (t v = β v)
  left_inv t := by
    funext v
    rcases Bool.eq_false_or_eq_true (t v) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (β v) with h2 | h2 <;> simp [h1, h2]
  right_inv t := by
    funext v
    rcases Bool.eq_false_or_eq_true (t v) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (β v) with h2 | h2 <;> simp [h1, h2]

/-- The raw sample list of a double layout, own state (`1` = B, `2` = C) and orientation. -/
def sampleD : Layout → ℕ → Bool → List DonorPanels.Sample
  | .l310, 2, false => DonorPanels.S310c0
  | .l310, 2, true => DonorPanels.S310c1
  | .l310, _, false => DonorPanels.S310b0
  | .l310, _, true => DonorPanels.S310b1
  | .l311, 2, false => DonorPanels.S311c0
  | .l311, 2, true => DonorPanels.S311c1
  | .l311, _, false => DonorPanels.S311b0
  | .l311, _, true => DonorPanels.S311b1
  | .l320, 2, false => DonorPanels.S320c0
  | .l320, 2, true => DonorPanels.S320c1
  | .l320, _, false => DonorPanels.S320b0
  | .l320, _, true => DonorPanels.S320b1
  | .l321, 2, false => DonorPanels.S321c0
  | .l321, 2, true => DonorPanels.S321c1
  | .l321, _, false => DonorPanels.S321b0
  | .l321, _, true => DonorPanels.S321b1
  | .l330, 2, false => DonorPanels.S330c0
  | .l330, 2, true => DonorPanels.S330c1
  | .l330, _, false => DonorPanels.S330b0
  | .l330, _, true => DonorPanels.S330b1
  | .l331, 2, false => DonorPanels.S331c0
  | .l331, 2, true => DonorPanels.S331c1
  | .l331, _, false => DonorPanels.S331b0
  | .l331, _, true => DonorPanels.S331b1
  | _, _, _ => []

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

/-- **The raw-bits link for a doubly represented donor.** -/
theorem rawLinkD (reg : D.Regular) (hh : D.Distinct) {i : J} (P : D.Doubled i) (u : Data)
    (T : ℕ → Bool) :
    8 * D.mean (fun x s => if (Profile.double P).addr x s = u ∧
        T (rawBitsD (observe (D.doubleRows i P.i P.k P.l P.zero P.d P.b P.c) x)) = true
      then tableSource (Profile.double P).code ((Profile.double P).read x s) else 0) =
    ((∑ c ∈ (range 16).filter (fun c => T c = true), classSumD (Profile.double P).code u c : Int) : ℝ)
      / 50000000000 / 128 := by
  set L := (Profile.double P).code
  set β : Fin 4 → Bool := ![P.zero, P.d, P.b, P.c]
  have fresh : D.Fresh (D.doubleRows i P.i P.k P.l P.zero P.d P.b P.c) := (freeDouble hh P).fresh
  have inj : Function.Injective ![i, P.i, P.k, P.l] := (freeDouble hh P).coin_inj
  let G' : (Option (Option (Fin 4)) → F) → (Fin 4 → Bool) → ℝ := fun v t =>
    if (encode (doubleRead v t)).1 = u ∧ T (rawBitsD v) = true then tableSource L (doubleRead v t) else 0
  let G : (Option (Option (Fin 4)) → F) → (Fin 4 → Bool) → ℝ := fun v t => G' v (flipBy4 β t)
  have e : (fun x s => if (Profile.double P).addr x s = u ∧
        T (rawBitsD (observe (D.doubleRows i P.i P.k P.l P.zero P.d P.b P.c) x)) = true
      then tableSource L ((Profile.double P).read x s) else 0) =
      (fun x s => G (observe (D.doubleRows i P.i P.k P.l P.zero P.d P.b P.c) x)
        (s ∘ ![i, P.i, P.k, P.l])) := by
    funext x s
    simp only [G, G', Profile.addr, read_double_observe]
    rfl
  rw [e, D.local_table reg.complete fresh _ inj G]
  have rot : ∀ v, (∑ t, G v t) = ∑ t, G' v t := fun v => Equiv.sum_comp (flipBy4 β) (G' v)
  have hG' : ∀ v t, G' v t = (if (encode (doubleRead v t)).1 = u ∧ T (rawBitsD v) = true
      then (clipC L (doubleRead v t) : ℝ) else 0) / 50000000000 := by
    intro v t
    simp only [G']
    split_ifs <;> simp [tableSource_clipC]
  have split := sum_split_class16 (α := (Option (Option (Fin 4)) → F) × (Fin 4 → Bool))
    (fun p => rawBitsD p.1) (fun p => rawBitsD_lt p.1)
    (fun p => (encode (doubleRead p.1 p.2)).1 = u) T (fun p => (clipC L (doubleRead p.1 p.2) : ℝ))
  rw [Fintype.sum_prod_type] at split
  simp only at split
  have hcls : ∀ c, ((classSumD L u c : Int) : ℝ) = ∑ v : Option (Option (Fin 4)) → F, ∑ t : Fin 4 → Bool,
      if (encode (doubleRead v t)).1 = u ∧ rawBitsD v = c then (clipC L (doubleRead v t) : ℝ) else 0 := by
    intro c
    unfold classSumD
    push_cast
    rfl
  have hsum : ((∑ c ∈ (range 16).filter (fun c => T c = true), classSumD L u c : Int) : ℝ) =
      ∑ c ∈ (range 16).filter (fun c => T c = true),
        ∑ p : (Option (Option (Fin 4)) → F) × (Fin 4 → Bool),
        if (encode (doubleRead p.1 p.2)).1 = u ∧ rawBitsD p.1 = c
        then (clipC L (doubleRead p.1 p.2) : ℝ) else 0 := by
    push_cast
    apply sum_congr rfl
    intro c _
    rw [hcls c, Fintype.sum_prod_type]
  have key : (∑ v : Option (Option (Fin 4)) → F, ∑ t : Fin 4 → Bool, G v t) =
      ((∑ c ∈ (range 16).filter (fun c => T c = true), classSumD L u c : Int) : ℝ) / 50000000000 := by
    rw [Finset.sum_congr rfl (fun v _ => rot v)]
    simp only [hG', ← sum_div]
    rw [split, hsum]
  have hc : (Fintype.card (Option (Option (Fin 4)) → F) : ℝ) = 64 := by
    simp [Fintype.card_option]
  have hs : samples (Fin 4) = 16 := by
    simp [samples]
  have final : 8 * ((∑ v : Option (Option (Fin 4)) → F, ∑ t : Fin 4 → Bool, G v t) /
      ((Fintype.card (Option (Option (Fin 4)) → F) : ℝ) * samples (Fin 4))) =
      ((∑ c ∈ (range 16).filter (fun c => T c = true), classSumD L u c : Int) : ℝ) / 50000000000 / 128 := by
    rw [key, hc, hs]
    ring
  convert final using 3
  all_goals (congr! 3)

/-- The probability of an own datum and a raw-bit test at a double donor. -/
theorem rawCountD (reg : D.Regular) (hh : D.Distinct) {i : J} (P : D.Doubled i) (u : Data)
    (T : ℕ → Bool) :
    8 * D.mean (fun x s => if (Profile.double P).addr x s = u ∧
        T (rawBitsD (observe (D.doubleRows i P.i P.k P.l P.zero P.d P.b P.c) x)) = true
      then (1:ℝ) else 0) =
    ((∑ c ∈ (range 16).filter (fun c => T c = true), classCountD u c : Int) : ℝ) / 128 := by
  set β : Fin 4 → Bool := ![P.zero, P.d, P.b, P.c]
  have fresh : D.Fresh (D.doubleRows i P.i P.k P.l P.zero P.d P.b P.c) := (freeDouble hh P).fresh
  have inj : Function.Injective ![i, P.i, P.k, P.l] := (freeDouble hh P).coin_inj
  let G' : (Option (Option (Fin 4)) → F) → (Fin 4 → Bool) → ℝ := fun v t =>
    if (encode (doubleRead v t)).1 = u ∧ T (rawBitsD v) = true then (1:ℝ) else 0
  let G : (Option (Option (Fin 4)) → F) → (Fin 4 → Bool) → ℝ := fun v t => G' v (flipBy4 β t)
  have e : (fun x s => if (Profile.double P).addr x s = u ∧
        T (rawBitsD (observe (D.doubleRows i P.i P.k P.l P.zero P.d P.b P.c) x)) = true
      then (1:ℝ) else 0) =
      (fun x s => G (observe (D.doubleRows i P.i P.k P.l P.zero P.d P.b P.c) x)
        (s ∘ ![i, P.i, P.k, P.l])) := by
    funext x s
    simp only [G, G', Profile.addr, read_double_observe]
    rfl
  rw [e, D.local_table reg.complete fresh _ inj G]
  have rot : ∀ v, (∑ t, G v t) = ∑ t, G' v t := fun v => Equiv.sum_comp (flipBy4 β) (G' v)
  have split := sum_split_class16 (α := (Option (Option (Fin 4)) → F) × (Fin 4 → Bool))
    (fun p => rawBitsD p.1) (fun p => rawBitsD_lt p.1)
    (fun p => (encode (doubleRead p.1 p.2)).1 = u) T (fun _ => (1:ℝ))
  rw [Fintype.sum_prod_type] at split
  simp only at split
  have hcls : ∀ c, ((classCountD u c : Int) : ℝ) = ∑ v : Option (Option (Fin 4)) → F, ∑ t : Fin 4 → Bool,
      if (encode (doubleRead v t)).1 = u ∧ rawBitsD v = c then (1:ℝ) else 0 := by
    intro c
    unfold classCountD
    push_cast
    rfl
  have hsum : ((∑ c ∈ (range 16).filter (fun c => T c = true), classCountD u c : Int) : ℝ) =
      ∑ c ∈ (range 16).filter (fun c => T c = true),
        ∑ p : (Option (Option (Fin 4)) → F) × (Fin 4 → Bool),
        if (encode (doubleRead p.1 p.2)).1 = u ∧ rawBitsD p.1 = c then (1:ℝ) else 0 := by
    push_cast
    apply sum_congr rfl
    intro c _
    rw [hcls c, Fintype.sum_prod_type]
  have key : (∑ v : Option (Option (Fin 4)) → F, ∑ t : Fin 4 → Bool, G v t) =
      ((∑ c ∈ (range 16).filter (fun c => T c = true), classCountD u c : Int) : ℝ) := by
    rw [Finset.sum_congr rfl (fun v _ => rot v)]
    rw [split, hsum]
  have hc : (Fintype.card (Option (Option (Fin 4)) → F) : ℝ) = 64 := by
    simp [Fintype.card_option]
  have hs : samples (Fin 4) = 16 := by
    simp [samples]
  have final : 8 * ((∑ v : Option (Option (Fin 4)) → F, ∑ t : Fin 4 → Bool, G v t) /
      ((Fintype.card (Option (Option (Fin 4)) → F) : ℝ) * samples (Fin 4))) =
      ((∑ c ∈ (range 16).filter (fun c => T c = true), classCountD u c : Int) : ℝ) / 128 := by
    rw [key, hc, hs]
    ring
  convert final using 3
  all_goals (congr! 3)

theorem classOKD_double {k : J} (P : D.Doubled k) (st : ℕ) (hst : st = 1 ∨ st = 2) (t : Bool) :
    classOKD (Profile.double P).code st t (sampleD (Profile.double P).code st t) = true := by
  have hc : (Profile.double P).code = doubleCode (D.kind P.i) P.flag := rfl
  rw [hc]
  unfold doubleCode
  split_ifs <;> rcases hst with rfl | rfl <;> cases t
  all_goals first
    | (rw [show sampleD .l310 1 false = DonorPanels.S310b0 from rfl]; exact classD_310b0)
    | (rw [show sampleD .l310 1 true = DonorPanels.S310b1 from rfl]; exact classD_310b1)
    | (rw [show sampleD .l310 2 false = DonorPanels.S310c0 from rfl]; exact classD_310c0)
    | (rw [show sampleD .l310 2 true = DonorPanels.S310c1 from rfl]; exact classD_310c1)
    | (rw [show sampleD .l311 1 false = DonorPanels.S311b0 from rfl]; exact classD_311b0)
    | (rw [show sampleD .l311 1 true = DonorPanels.S311b1 from rfl]; exact classD_311b1)
    | (rw [show sampleD .l311 2 false = DonorPanels.S311c0 from rfl]; exact classD_311c0)
    | (rw [show sampleD .l311 2 true = DonorPanels.S311c1 from rfl]; exact classD_311c1)
    | (rw [show sampleD .l320 1 false = DonorPanels.S320b0 from rfl]; exact classD_320b0)
    | (rw [show sampleD .l320 1 true = DonorPanels.S320b1 from rfl]; exact classD_320b1)
    | (rw [show sampleD .l320 2 false = DonorPanels.S320c0 from rfl]; exact classD_320c0)
    | (rw [show sampleD .l320 2 true = DonorPanels.S320c1 from rfl]; exact classD_320c1)
    | (rw [show sampleD .l321 1 false = DonorPanels.S321b0 from rfl]; exact classD_321b0)
    | (rw [show sampleD .l321 1 true = DonorPanels.S321b1 from rfl]; exact classD_321b1)
    | (rw [show sampleD .l321 2 false = DonorPanels.S321c0 from rfl]; exact classD_321c0)
    | (rw [show sampleD .l321 2 true = DonorPanels.S321c1 from rfl]; exact classD_321c1)
    | (rw [show sampleD .l330 1 false = DonorPanels.S330b0 from rfl]; exact classD_330b0)
    | (rw [show sampleD .l330 1 true = DonorPanels.S330b1 from rfl]; exact classD_330b1)
    | (rw [show sampleD .l330 2 false = DonorPanels.S330c0 from rfl]; exact classD_330c0)
    | (rw [show sampleD .l330 2 true = DonorPanels.S330c1 from rfl]; exact classD_330c1)
    | (rw [show sampleD .l331 1 false = DonorPanels.S331b0 from rfl]; exact classD_331b0)
    | (rw [show sampleD .l331 1 true = DonorPanels.S331b1 from rfl]; exact classD_331b1)
    | (rw [show sampleD .l331 2 false = DonorPanels.S331c0 from rfl]; exact classD_331c0)
    | (rw [show sampleD .l331 2 true = DonorPanels.S331c1 from rfl]; exact classD_331c1)

/-- **The raw-bits link for a double donor against the donor checks' samples.** -/
theorem rawLinkD_samples (reg : D.Regular) (hh : D.Distinct) {i : J} (P : D.Doubled i)
    (st : ℕ) (hst : st = 1 ∨ st = 2) (t : Bool) (T : ℕ → Bool) :
    8 * D.mean (fun x s => if (Profile.double P).addr x s = activeDatum st t ∧
        T (rawBitsD (observe (D.doubleRows i P.i P.k P.l P.zero P.d P.b P.c) x)) = true
      then tableSource (Profile.double P).code ((Profile.double P).read x s) else 0) =
      (DonorPanels.total ((sampleD (Profile.double P).code st t).filter (fun e => T e.1))
          (fun e => DonorPanels.clip e.2.2) : ℝ) / 50000000000 / 128 ∧
    8 * D.mean (fun x s => if (Profile.double P).addr x s = activeDatum st t ∧
        T (rawBitsD (observe (D.doubleRows i P.i P.k P.l P.zero P.d P.b P.c) x)) = true
      then (1:ℝ) else 0) =
      (((sampleD (Profile.double P).code st t).filter (fun e => T e.1)).length : ℝ) / 128 := by
  have ok := classOKD_double P st hst t
  unfold classOKD at ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨hbits, hcls⟩ := ok
  constructor
  · rw [rawLinkD reg hh P (activeDatum st t) T,
      total_filter_split16 _ (fun e he => hbits e he) T]
    congr 3
    apply sum_congr rfl
    intro c hc
    have hc16 : c < 16 := (mem_range.mp (mem_filter.mp hc).1)
    exact (hcls c hc16).1
  · rw [rawCountD reg hh P (activeDatum st t) T]
    have hl := length_filter_split16 _ (fun e he => hbits e he) T
    have : ((∑ c ∈ (range 16).filter (fun c => T c = true), classCountD (activeDatum st t) c : Int) : ℝ) =
        (((sampleD (Profile.double P).code st t).filter (fun e => T e.1)).length : ℝ) := by
      rw [show (((sampleD (Profile.double P).code st t).filter (fun e => T e.1)).length : ℝ) =
          ((((sampleD (Profile.double P).code st t).filter (fun e => T e.1)).length : Int) : ℝ) by
            push_cast; rfl, hl]
      congr 1
      apply sum_congr rfl
      intro c hc
      have hc16 : c < 16 := (mem_range.mp (mem_filter.mp hc).1)
      exact (hcls c hc16).2
    rw [this]

end System

end Reservations.Selection
