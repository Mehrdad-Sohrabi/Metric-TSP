import Reservations.MeanLowerAll

/-!
# A computable table lookup, and the link from the raw panel bits to the semantic panel law

`Selection.lookup` picks a cell through `Exists.choose`, so the kernel cannot evaluate `retrieve`.
`lookupC` uses `List.find?`; on a checked list (keys without repetition) the two agree for every key
(`lookup_eq_lookupC`, a structural proof), hence `retrieve = retrieveC` (`retrieve_eq_retrieveC`).

For a singly represented donor the script's raw panel bits `z + 2g + 4d` are the bits of three of
its fresh rows: the first lower slot, and the marks of its two lower owners (`rawBitsS`). For any
own datum `u` and any test `T` on these bits, the semantic conditional sum of the table source is
the sum over the corresponding raw entries (`rawLinkS`): the kernel evaluates the sum over all row
values and coins, one bit class at a time (`classSumS`), and checks it against the sample lists of
`DonorPanelEstimates` (`classS_…`). Unlike the multiplicity sums of `DonorLaw`, this keeps the bits
on which the homogeneous tests of the source estimates condition.
-/

noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table LocalBits
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-- The first cell with the given key (computable). -/
def lookupC (xs : List Cell) (k : ℕ) : Cell := (xs.find? (fun c => c.key == k)).getD ⟨k, 0, 0, []⟩

/-- On a checked table the two lookups agree for every key. -/
theorem lookup_eq_lookupC {L : ℕ} {T : Data → List Cell} (h : Checked L T) (u : Data) (k : ℕ) :
    lookup (T u) k = lookupC (T u) k := by
  unfold lookup lookupC
  split_ifs with hex
  · have hspec := hex.choose_spec
    cases hf : (T u).find? (fun c => c.key == k) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf hex.choose hspec.1
      simp [hspec.2] at this
    | some c' =>
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      simp only [Option.getD_some]
      apply List.inj_on_of_nodup_map (h.key_uniq u) hspec.1 h2
      simp only [beq_iff_eq] at h1
      rw [hspec.2, h1]
  · cases hf : (T u).find? (fun c => c.key == k) with
    | none => rfl
    | some c' =>
      exfalso
      apply hex
      have h1 := List.find?_some hf
      simp only [beq_iff_eq] at h1
      exact ⟨c', List.mem_of_find?_eq_some hf, h1⟩

def retrieveC (L : Layout) (o : Readout) : Cell := lookupC (table L (encode o).1) o.key

theorem retrieve_eq_retrieveC (L : Layout) (o : Readout) : retrieve L o = retrieveC L o :=
  lookup_eq_lookupC (actual_checked L) _ _

/-- The clipped negative entry `min(E, max(0, entry + d))` of a readout, computably. -/
def clipC (L : Layout) (o : Readout) : Int :=
  clipZ ((retrieveC L o).neg (rightBit (encode o).1))

theorem tableSource_clipC (L : Layout) (o : Readout) :
    System.tableSource L o = (clipC L o : ℝ) / 50000000000 := by
  unfold System.tableSource System.negEntry clipC
  rw [← clip_real, retrieve_eq_retrieveC]

/-- The raw panel bits `z + 2g + 4d` of a single readout's rows. -/
def rawBitsS (w : Option (Fin 4) → F) : ℕ :=
  (w (some 0)).val + 2 * (w (some 1)).val + 4 * (w (some 3)).val

theorem rawBitsS_lt (w : Option (Fin 4) → F) : rawBitsS w < 8 := by
  have h0 := (w (some 0)).isLt
  have h1 := (w (some 1)).isLt
  have h3 := (w (some 3)).isLt
  unfold rawBitsS
  change (w (some 0)).val < 2 at h0
  change (w (some 1)).val < 2 at h1
  change (w (some 3)).val < 2 at h3
  omega

/-- The sum over one raw bit class of a single layout at own datum `u`. -/
def classSumS (L : Layout) (u : Data) (c : ℕ) : Int :=
  ∑ w : Option (Fin 4) → F, ∑ t : Fin 3 → Bool,
    if (encode (singleRead w t)).1 = u ∧ rawBitsS w = c then clipC L (singleRead w t) else 0

/-- The number of row values and coins in one raw bit class at own datum `u`. -/
def classCountS (u : Data) (c : ℕ) : Int :=
  ∑ w : Option (Fin 4) → F, ∑ t : Fin 3 → Bool,
    if (encode (singleRead w t)).1 = u ∧ rawBitsS w = c then 1 else 0

/-- The own datum of an active donor in state B (`st = 1`) or C (`st = 2`) with orientation `t`. -/
def activeDatum (st : ℕ) (t : Bool) : Data := ((if st = 1 then 1 else 0 : F), (0 : F), t)

/-- The class sums agree with the raw sample lists of the donor checks. -/
def classOK (L : Layout) (st : ℕ) (t : Bool) (S : List DonorPanels.Sample) : Bool :=
  S.all (fun e => e.1 < 8) &&
  (List.range 8).all fun c =>
    classSumS L (activeDatum st t) c ==
      DonorPanels.total (S.filter (fun e => e.1 == c)) (fun e => DonorPanels.clip e.2.2) &&
    classCountS (activeDatum st t) c == ((S.filter (fun e => e.1 == c)).length : Int)

theorem classS_100c0 : classOK .l100 2 false DonorPanels.S100c0 = true := by
  decide +kernel

theorem classS_100c1 : classOK .l100 2 true DonorPanels.S100c1 = true := by
  decide +kernel

theorem classS_100b0 : classOK .l100 1 false DonorPanels.S100b0 = true := by
  decide +kernel

theorem classS_100b1 : classOK .l100 1 true DonorPanels.S100b1 = true := by
  decide +kernel

theorem classS_200c0 : classOK .l200 2 false DonorPanels.S200c0 = true := by
  decide +kernel

theorem classS_200c1 : classOK .l200 2 true DonorPanels.S200c1 = true := by
  decide +kernel

theorem classS_200b0 : classOK .l200 1 false DonorPanels.S200b0 = true := by
  decide +kernel

theorem classS_200b1 : classOK .l200 1 true DonorPanels.S200b1 = true := by
  decide +kernel

/-- Splitting a filtered sum by the value of a function below `8`. -/
theorem sum_split_class {α : Type} [Fintype α] (f : α → ℕ) (hf : ∀ a, f a < 8) (P : α → Prop)
    [DecidablePred P] (T : ℕ → Bool) (h : α → ℝ) :
    (∑ a, if P a ∧ T (f a) = true then h a else 0) =
      ∑ c ∈ (range 8).filter (fun c => T c = true), ∑ a, if P a ∧ f a = c then h a else 0 := by
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases hP : P a
  · simp only [hP, true_and]
    rw [Finset.sum_ite_eq]
    simp [hf a]
  · simp [hP]

/-- The coin relabelling `t ↦ (t = β)`, an involution. -/
def flipBy (β : Fin 3 → Bool) : (Fin 3 → Bool) ≃ (Fin 3 → Bool) where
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

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

/-- **The raw-bits link for a singly represented donor.** For an own datum `u` and a test `T` on
the raw panel bits, eight times the mean of the table source on the event is the class-sum over
the raw bit classes passing `T`, divided by `E` and the 32 raw entries. -/
theorem rawLinkS (reg : D.Regular) (hh : D.Distinct) {i : J} (q' : D.SinglePair i) (u : Data)
    (T : ℕ → Bool) :
    8 * D.mean (fun x s => if (Profile.single q').addr x s = u ∧
        T (rawBitsS (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x)) = true
      then tableSource (Profile.single q').code ((Profile.single q').read x s) else 0) =
    ((∑ c ∈ (range 8).filter (fun c => T c = true), classSumS (Profile.single q').code u c : Int) : ℝ)
      / 50000000000 / 32 := by
  set L := (Profile.single q').code
  set β : Fin 3 → Bool := ![q'.zero, q'.b, q'.c]
  have fresh : D.Fresh (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) := (freeSingle hh q').fresh
  have inj : Function.Injective ![i, q'.i, q'.k] := (freeSingle hh q').coin_inj
  let G' : (Option (Fin 4) → F) → (Fin 3 → Bool) → ℝ := fun w t =>
    if (encode (singleRead w t)).1 = u ∧ T (rawBitsS w) = true then tableSource L (singleRead w t) else 0
  let G : (Option (Fin 4) → F) → (Fin 3 → Bool) → ℝ := fun w t => G' w (flipBy β t)
  have e : (fun x s => if (Profile.single q').addr x s = u ∧
        T (rawBitsS (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x)) = true
      then tableSource L ((Profile.single q').read x s) else 0) =
      (fun x s => G (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![i, q'.i, q'.k])) := by
    funext x s
    simp only [G, G', Profile.addr, read_single_observe]
    rfl
  rw [e, D.local_table reg.complete fresh _ inj G]
  have rot : ∀ w, (∑ t, G w t) = ∑ t, G' w t := fun w => Equiv.sum_comp (flipBy β) (G' w)
  have hG' : ∀ w t, G' w t = (if (encode (singleRead w t)).1 = u ∧ T (rawBitsS w) = true
      then (clipC L (singleRead w t) : ℝ) else 0) / 50000000000 := by
    intro w t
    simp only [G']
    split_ifs <;> simp [tableSource_clipC]
  have split := sum_split_class (α := (Option (Fin 4) → F) × (Fin 3 → Bool))
    (fun p => rawBitsS p.1) (fun p => rawBitsS_lt p.1)
    (fun p => (encode (singleRead p.1 p.2)).1 = u) T (fun p => (clipC L (singleRead p.1 p.2) : ℝ))
  rw [Fintype.sum_prod_type] at split
  simp only at split
  have hcls : ∀ c, ((classSumS L u c : Int) : ℝ) = ∑ w : Option (Fin 4) → F, ∑ t : Fin 3 → Bool,
      if (encode (singleRead w t)).1 = u ∧ rawBitsS w = c then (clipC L (singleRead w t) : ℝ) else 0 := by
    intro c
    unfold classSumS
    push_cast
    rfl
  have hsum : ((∑ c ∈ (range 8).filter (fun c => T c = true), classSumS L u c : Int) : ℝ) =
      ∑ c ∈ (range 8).filter (fun c => T c = true), ∑ p : (Option (Fin 4) → F) × (Fin 3 → Bool),
        if (encode (singleRead p.1 p.2)).1 = u ∧ rawBitsS p.1 = c
        then (clipC L (singleRead p.1 p.2) : ℝ) else 0 := by
    push_cast
    apply sum_congr rfl
    intro c _
    rw [hcls c, Fintype.sum_prod_type]
  have key : (∑ w : Option (Fin 4) → F, ∑ t : Fin 3 → Bool, G w t) =
      ((∑ c ∈ (range 8).filter (fun c => T c = true), classSumS L u c : Int) : ℝ) / 50000000000 := by
    rw [Finset.sum_congr rfl (fun w _ => rot w)]
    simp only [hG', ← sum_div]
    rw [split, hsum]
  have hc : (Fintype.card (Option (Fin 4) → F) : ℝ) = 32 := by
    simp [Fintype.card_option]
  have hs : samples (Fin 3) = 8 := by
    simp [samples]
  have final : 8 * ((∑ w : Option (Fin 4) → F, ∑ t : Fin 3 → Bool, G w t) /
      ((Fintype.card (Option (Fin 4) → F) : ℝ) * samples (Fin 3))) =
      ((∑ c ∈ (range 8).filter (fun c => T c = true), classSumS L u c : Int) : ℝ) / 50000000000 / 32 := by
    rw [key, hc, hs]
    ring
  convert final using 3
  all_goals (congr! 3)

/-- The probability of an own datum and a raw-bit test: eight times its mean is the class count
over the raw bit classes passing `T`, divided by the 32 raw entries. -/
theorem rawCountS (reg : D.Regular) (hh : D.Distinct) {i : J} (q' : D.SinglePair i) (u : Data)
    (T : ℕ → Bool) :
    8 * D.mean (fun x s => if (Profile.single q').addr x s = u ∧
        T (rawBitsS (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x)) = true
      then (1:ℝ) else 0) =
    ((∑ c ∈ (range 8).filter (fun c => T c = true), classCountS u c : Int) : ℝ) / 32 := by
  set L := (Profile.single q').code
  set β : Fin 3 → Bool := ![q'.zero, q'.b, q'.c]
  have fresh : D.Fresh (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) := (freeSingle hh q').fresh
  have inj : Function.Injective ![i, q'.i, q'.k] := (freeSingle hh q').coin_inj
  let G' : (Option (Fin 4) → F) → (Fin 3 → Bool) → ℝ := fun w t =>
    if (encode (singleRead w t)).1 = u ∧ T (rawBitsS w) = true then (1:ℝ) else 0
  let G : (Option (Fin 4) → F) → (Fin 3 → Bool) → ℝ := fun w t => G' w (flipBy β t)
  have e : (fun x s => if (Profile.single q').addr x s = u ∧
        T (rawBitsS (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x)) = true
      then (1:ℝ) else 0) =
      (fun x s => G (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![i, q'.i, q'.k])) := by
    funext x s
    simp only [G, G', Profile.addr, read_single_observe]
    rfl
  rw [e, D.local_table reg.complete fresh _ inj G]
  have rot : ∀ w, (∑ t, G w t) = ∑ t, G' w t := fun w => Equiv.sum_comp (flipBy β) (G' w)
  have hG' : ∀ w t, G' w t = (if (encode (singleRead w t)).1 = u ∧ T (rawBitsS w) = true
      then (1:ℝ) else 0) := fun _ _ => rfl
  have split := sum_split_class (α := (Option (Fin 4) → F) × (Fin 3 → Bool))
    (fun p => rawBitsS p.1) (fun p => rawBitsS_lt p.1)
    (fun p => (encode (singleRead p.1 p.2)).1 = u) T (fun _ => (1:ℝ))
  rw [Fintype.sum_prod_type] at split
  simp only at split
  have hcls : ∀ c, ((classCountS u c : Int) : ℝ) = ∑ w : Option (Fin 4) → F, ∑ t : Fin 3 → Bool,
      if (encode (singleRead w t)).1 = u ∧ rawBitsS w = c then (1:ℝ) else 0 := by
    intro c
    unfold classCountS
    push_cast
    rfl
  have hsum : ((∑ c ∈ (range 8).filter (fun c => T c = true), classCountS u c : Int) : ℝ) =
      ∑ c ∈ (range 8).filter (fun c => T c = true), ∑ p : (Option (Fin 4) → F) × (Fin 3 → Bool),
        if (encode (singleRead p.1 p.2)).1 = u ∧ rawBitsS p.1 = c
        then (1:ℝ) else 0 := by
    push_cast
    apply sum_congr rfl
    intro c _
    rw [hcls c, Fintype.sum_prod_type]
  have key : (∑ w : Option (Fin 4) → F, ∑ t : Fin 3 → Bool, G w t) =
      ((∑ c ∈ (range 8).filter (fun c => T c = true), classCountS u c : Int) : ℝ) := by
    rw [Finset.sum_congr rfl (fun w _ => rot w)]
    simp only [hG']
    rw [split, hsum]
  have hc : (Fintype.card (Option (Fin 4) → F) : ℝ) = 32 := by
    simp [Fintype.card_option]
  have hs : samples (Fin 3) = 8 := by
    simp [samples]
  have final : 8 * ((∑ w : Option (Fin 4) → F, ∑ t : Fin 3 → Bool, G w t) /
      ((Fintype.card (Option (Fin 4) → F) : ℝ) * samples (Fin 3))) =
      ((∑ c ∈ (range 8).filter (fun c => T c = true), classCountS u c : Int) : ℝ) / 32 := by
    rw [key, hc, hs]
    ring
  convert final using 3
  all_goals (congr! 3)

end System

/-- A list sum filtered by a bit test splits over the bit classes passing the test. -/
theorem total_filter_split (S : List DonorPanels.Sample) (hS : ∀ e ∈ S, e.1 < 8) (T : ℕ → Bool)
    (f : DonorPanels.Sample → Int) :
    DonorPanels.total (S.filter (fun e => T e.1)) f =
      ∑ c ∈ (range 8).filter (fun c => T c = true),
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

/-- A count filtered by a bit test splits over the bit classes passing the test. -/
theorem length_filter_split (S : List DonorPanels.Sample) (hS : ∀ e ∈ S, e.1 < 8) (T : ℕ → Bool) :
    ((S.filter (fun e => T e.1)).length : Int) =
      ∑ c ∈ (range 8).filter (fun c => T c = true), ((S.filter (fun e => e.1 == c)).length : Int) := by
  have h := total_filter_split S hS T (fun _ => 1)
  have e1 : ∀ xs : List DonorPanels.Sample, DonorPanels.total xs (fun _ => 1) = (xs.length : Int) := by
    intro xs
    induction xs with
    | nil => simp [DonorPanels.total]
    | cons x xs ih => simp [DonorPanels.total] at ih ⊢; omega
  simp only [e1] at h
  exact h

/-- The raw sample list of a single layout, own state (`1` = B, `2` = C) and orientation. -/
def sampleS : Layout → ℕ → Bool → List DonorPanels.Sample
  | .l100, 2, false => DonorPanels.S100c0
  | .l100, 2, true => DonorPanels.S100c1
  | .l100, _, false => DonorPanels.S100b0
  | .l100, _, true => DonorPanels.S100b1
  | .l200, 2, false => DonorPanels.S200c0
  | .l200, 2, true => DonorPanels.S200c1
  | .l200, _, false => DonorPanels.S200b0
  | .l200, _, true => DonorPanels.S200b1
  | _, _, _ => []

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

theorem classOK_single {k : J} (q' : D.SinglePair k) (st : ℕ) (hst : st = 1 ∨ st = 2) (t : Bool) :
    classOK (Profile.single q').code st t (sampleS (Profile.single q').code st t) = true := by
  by_cases hp : D.pairedChild k
  · have hc : (Profile.single q').code = .l200 := by simp [Profile.code, hp]
    rw [hc]
    rcases hst with rfl | rfl <;> cases t
    · rw [show sampleS .l200 1 false = DonorPanels.S200b0 from rfl]; exact classS_200b0
    · rw [show sampleS .l200 1 true = DonorPanels.S200b1 from rfl]; exact classS_200b1
    · rw [show sampleS .l200 2 false = DonorPanels.S200c0 from rfl]; exact classS_200c0
    · rw [show sampleS .l200 2 true = DonorPanels.S200c1 from rfl]; exact classS_200c1
  · have hc : (Profile.single q').code = .l100 := by simp [Profile.code, hp]
    rw [hc]
    rcases hst with rfl | rfl <;> cases t
    · rw [show sampleS .l100 1 false = DonorPanels.S100b0 from rfl]; exact classS_100b0
    · rw [show sampleS .l100 1 true = DonorPanels.S100b1 from rfl]; exact classS_100b1
    · rw [show sampleS .l100 2 false = DonorPanels.S100c0 from rfl]; exact classS_100c0
    · rw [show sampleS .l100 2 true = DonorPanels.S100c1 from rfl]; exact classS_100c1

/-- **The raw-bits link against the donor checks' samples.** For an active own datum (state B or C)
and any test on the raw panel bits, the semantic sum of the table source equals the sum of the
clipped entries of the raw samples passing the test, and the probability of the event equals their
number, both over the 32 raw entries. -/
theorem rawLink_samples (reg : D.Regular) (hh : D.Distinct) {i : J} (q' : D.SinglePair i)
    (st : ℕ) (hst : st = 1 ∨ st = 2) (t : Bool) (T : ℕ → Bool) :
    8 * D.mean (fun x s => if (Profile.single q').addr x s = activeDatum st t ∧
        T (rawBitsS (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x)) = true
      then tableSource (Profile.single q').code ((Profile.single q').read x s) else 0) =
      (DonorPanels.total ((sampleS (Profile.single q').code st t).filter (fun e => T e.1))
          (fun e => DonorPanels.clip e.2.2) : ℝ) / 50000000000 / 32 ∧
    8 * D.mean (fun x s => if (Profile.single q').addr x s = activeDatum st t ∧
        T (rawBitsS (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x)) = true
      then (1:ℝ) else 0) =
      (((sampleS (Profile.single q').code st t).filter (fun e => T e.1)).length : ℝ) / 32 := by
  have ok := classOK_single q' st hst t
  unfold classOK at ok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨hbits, hcls⟩ := ok
  constructor
  · rw [rawLinkS reg hh q' (activeDatum st t) T,
      total_filter_split _ (fun e he => hbits e he) T]
    congr 3
    apply sum_congr rfl
    intro c hc
    have hc8 : c < 8 := (mem_range.mp (mem_filter.mp hc).1)
    exact (hcls c hc8).1
  · rw [rawCountS reg hh q' (activeDatum st t) T]
    have hl := length_filter_split _ (fun e he => hbits e he) T
    have : ((∑ c ∈ (range 8).filter (fun c => T c = true), classCountS (activeDatum st t) c : Int) : ℝ) =
        (((sampleS (Profile.single q').code st t).filter (fun e => T e.1)).length : ℝ) := by
      rw [show (((sampleS (Profile.single q').code st t).filter (fun e => T e.1)).length : ℝ) =
          ((((sampleS (Profile.single q').code st t).filter (fun e => T e.1)).length : Int) : ℝ) by
            push_cast; rfl, hl]
      congr 1
      apply sum_congr rfl
      intro c hc
      have hc8 : c < 8 := (mem_range.mp (mem_filter.mp hc).1)
      exact (hcls c hc8).2
    rw [this]

end System

end Reservations.Selection
