import Reservations.OwnerStatements

/-!
# `EarlyBounds` from needs that read only their own level

A quantity is *readable below `n`* (`Readable D n f`) if it reads only the mask tests below `n`
and the designation coins of the owners below `n`. Everything that enters the slot sources of
an owner `k` is readable below `D.ht k + 1`: its symbols, readouts, items and events, its ledger
(whose history symbols come from owners below `k`), `booked`, `floorCharge` and the plan's floors
— with one exception, the plan's `need` functions, which are free data.

So if the plan's needs read only their own level (`NeedsReadable`), the parent's B excess at a
child of a type-one parent reads only the levels below the child, which is exactly `early`.
`earlyBounds_of_readable` discharges `EarlyBounds` for every such plan. This is the manuscript's
observation that the transfer to a child uses only data fixed before the child's own pivot
(Draft 7502–7548).
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- `f` reads only the mask tests below `n` and the coins of the owners below `n`. -/
def Readable (D : System I J A) (n : ℕ) {β : Type} (f : Mask A → (J → Bool) → β) : Prop :=
  (∀ l, n ≤ l → ∀ x s, f (x + D.test l) s = f x s) ∧
  ∀ x s s', (∀ i, D.ht i < n → s i = s' i) → f x s = f x s'

namespace Readable
variable {n m : ℕ} {β γ δ : Type}

theorem const (c : β) : D.Readable n (fun (_ : Mask A) (_ : J → Bool) => c) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem of_eq {f g : Mask A → (J → Bool) → β} (h : D.Readable n g)
    (e : ∀ x s, f x s = g x s) : D.Readable n f := by
  have hfg : f = g := funext fun x => funext fun s => e x s
  rw [hfg]
  exact h

theorem comp {f : Mask A → (J → Bool) → β} (h : D.Readable n f) (g : β → γ) :
    D.Readable n (fun x s => g (f x s)) :=
  ⟨fun l hl x s => congrArg g (h.1 l hl x s), fun x s s' e => congrArg g (h.2 x s s' e)⟩

theorem comp₂ {f : Mask A → (J → Bool) → β} {g : Mask A → (J → Bool) → γ}
    (hf : D.Readable n f) (hg : D.Readable n g) (k : β → γ → δ) :
    D.Readable n (fun x s => k (f x s) (g x s)) :=
  ⟨fun l hl x s => by
      show k (f (x + D.test l) s) (g (x + D.test l) s) = k (f x s) (g x s)
      rw [hf.1 l hl x s, hg.1 l hl x s],
   fun x s s' e => by
      show k (f x s) (g x s) = k (f x s') (g x s')
      rw [hf.2 x s s' e, hg.2 x s s' e]⟩

/-- A quantity chosen by a readable bit among readable quantities is readable. -/
theorem bind {C : Mask A → (J → Bool) → Bool} {G : Bool → Mask A → (J → Bool) → β}
    (hC : D.Readable n C) (hG : ∀ c, D.Readable n (G c)) :
    D.Readable n (fun x s => G (C x s) x s) :=
  ⟨fun l hl x s => by
      show G (C (x + D.test l) s) (x + D.test l) s = G (C x s) x s
      rw [hC.1 l hl x s]
      exact (hG (C x s)).1 l hl x s,
   fun x s s' e => by
      show G (C x s) x s = G (C x s') x s'
      rw [← hC.2 x s s' e]
      exact (hG (C x s)).2 x s s' e⟩

theorem pi {ι : Type} {f : Mask A → (J → Bool) → ι → β}
    (h : ∀ i, D.Readable n (fun x s => f x s i)) : D.Readable n f :=
  ⟨fun l hl x s => funext fun i => (h i).1 l hl x s,
   fun x s s' e => funext fun i => (h i).2 x s s' e⟩

theorem mono {f : Mask A → (J → Bool) → β} (h : D.Readable n f) (hnm : n ≤ m) :
    D.Readable m f :=
  ⟨fun l hl => h.1 l (hnm.trans hl),
   fun x s s' e => h.2 x s s' fun i hi => e i (hi.trans_le hnm)⟩

theorem mask {a : A} (ha : D.Below n a) :
    D.Readable n (fun (x : Mask A) (_ : J → Bool) => x a) :=
  ⟨fun l hl x _ => by simp [ha l hl], fun _ _ _ _ => rfl⟩

theorem coin {i : J} (hi : D.ht i < n) :
    D.Readable n (fun (_ : Mask A) (s : J → Bool) => s i) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ e => e i hi⟩

/-- Changing the coin of any owner, readable or not, keeps a readable quantity readable. -/
theorem flipped {f : Mask A → (J → Bool) → β} (h : D.Readable n f) (l : J) :
    D.Readable n (fun x s => f x (flip l s)) := by
  refine ⟨fun k hk x s => h.1 k hk x (flip l s), fun x s s' e => h.2 x _ _ fun i hi => ?_⟩
  unfold flip
  by_cases hil : i = l
  · subst hil
    simp [e i hi]
  · simp [hil, e i hi]

end Readable

variable [Fintype J]

omit [Fintype J] in
/-- A quantity readable below `ht j` does not depend on the later tests nor on the coin of `j`:
it is `early` for `j`. -/
theorem early_of_readable {j : J} {f : Draw J A} (h : D.Readable (D.ht j) f) : D.early j f :=
  ⟨fun s l hl x => h.1 l hl x s, fun x s => h.2 x (flip j s) s fun i hi => by
    have hij : i ≠ j := fun e => by subst e; exact lt_irrefl _ hi
    simp [flip, hij]⟩

section Basic

omit [Fintype J] in
theorem readable_value (i : J) (b : Bool) :
    D.Readable (D.ht i + 1) (fun (x : Mask A) (_ : J → Bool) => x (D.value i b)) :=
  Readable.mask (D.top i b).1

omit [Fintype J] in
theorem readable_mark (i : J) :
    D.Readable (D.ht i) (fun (x : Mask A) (_ : J → Bool) => x (D.mark i)) :=
  Readable.mask (D.mark_lower i)

omit [Fintype J] in
theorem readable_symbol (i : J) (b : Bool) :
    D.Readable (D.ht i + 1) (fun x s => D.symbol x s i b) := by
  have h1 := readable_value (D := D) i b
  have h2 := (readable_mark (D := D) i).mono (Nat.le_succ _)
  have h3 := (Readable.coin (D := D) (n := D.ht i + 1) (Nat.lt_succ_self (D.ht i))).comp
    (fun t => decide (t = b))
  exact Readable.of_eq ((h1.comp₂ h2 Prod.mk).comp₂ h3 (fun p t => digit p.1 p.2 t))
    (fun _ _ => rfl)

omit [Fintype J] in
theorem readable_symbol_le {i : J} {n : ℕ} (hi : D.ht i < n) (b : Bool) :
    D.Readable n (fun x s => D.symbol x s i b) :=
  (readable_symbol (D := D) i b).mono hi

end Basic

section Profiles
variable {j : J}

omit [Fintype J] in
/-- The readout of a profile reads only its owner's level and the levels below. -/
theorem readable_read (p : D.Profile j) : D.Readable (D.ht j + 1) p.read := by
  have hv (b : Bool) := readable_value (D := D) j b
  have hm := (readable_mark (D := D) j).mono (Nat.le_succ _)
  have hc (b : Bool) := (Readable.coin (D := D) (n := D.ht j + 1)
    (Nat.lt_succ_self (D.ht j))).comp (fun t => decide (t = b))
  cases p with
  | empty no =>
    exact Readable.of_eq (((hv false).comp₂ hm Prod.mk).comp₂ (hc false)
      (fun q t => (⟨q.1, q.2, t, 0⟩ : Readout))) (fun _ _ => rfl)
  | single h =>
    have hi : D.ht h.i < D.ht j + 1 := by have := h.earlier; have := h.below; omega
    have hk : D.ht h.k < D.ht j + 1 := by have := h.below; omega
    have hs := (readable_symbol_le (D := D) hi h.b).comp₂ (readable_symbol_le (D := D) hk h.c)
      (fun u v => 10*u + v)
    exact Readable.of_eq ((((hv h.zero).comp₂ hm Prod.mk).comp₂ (hc h.zero) Prod.mk).comp₂ hs
      (fun q t => (⟨q.1.1, q.1.2, q.2, t⟩ : Readout))) (fun _ _ => rfl)
  | double h =>
    have hi : D.ht h.i < D.ht j + 1 := by have := h.top; omega
    have hk : D.ht h.k < D.ht j + 1 := by have := h.top; have := h.lt; omega
    have hl : D.ht h.l < D.ht j + 1 := by have := h.top; have := h.lt'; omega
    have hs := (((readable_symbol_le (D := D) hi h.d).comp₂ (readable_symbol_le (D := D) hk h.b)
      (fun u v => 1000*u + 100*v)).comp₂ (readable_symbol_le (D := D) hi (!h.d))
      (fun u v => u + 10*v)).comp₂ (readable_symbol_le (D := D) hl h.c) (fun u v => u + v)
    exact Readable.of_eq ((((hv h.zero).comp₂ hm Prod.mk).comp₂ (hc h.zero) Prod.mk).comp₂ hs
      (fun q t => (⟨q.1.1, q.1.2, q.2, t⟩ : Readout))) (fun _ _ => rfl)

omit [Fintype J] in
theorem readable_item (p : D.Profile j) : D.Readable (D.ht j + 1) p.item :=
  Readable.of_eq ((readable_read p).comp (retrieve p.code)) (fun _ _ => rfl)

omit [Fintype J] in
theorem readable_addr (p : D.Profile j) : D.Readable (D.ht j + 1) p.addr :=
  Readable.of_eq ((readable_read p).comp (fun r => (encode r).1)) (fun _ _ => rfl)

theorem readable_event (p : D.Profile j) (k : ℕ) : D.Readable (D.ht j + 1) (p.event k) :=
  Readable.of_eq ((readable_item p).comp (fun c => ind (c.key = k))) (fun _ _ => rfl)

theorem readable_eligible (p : D.Profile j) : D.Readable (D.ht j + 1) p.eligible :=
  Readable.of_eq ((readable_item p).comp (fun c => ind (identical c.key ≠ true))) (fun _ _ => rfl)

theorem readable_protected (p : D.Profile j) :
    D.Readable (D.ht j + 1) (fun x s => p.protectedAt x s) :=
  Readable.of_eq ((readable_item p).comp (fun c => protectedPair (number p.code) c.key))
    (fun _ _ => rfl)

omit [Fintype J] in
/-- The history symbol of a double owner reads an owner strictly below its parent. -/
theorem readable_historySymbol (p : D.Doubled j) (q : D.Doubled p.i) :
    D.Readable (D.ht p.i) (p.symbol q) := by
  have hu : D.ht (p.unused q).1 < D.ht p.i := by
    have h1 := q.lt
    have h2 := q.lt'
    have h3 := q.top
    unfold Doubled.unused
    split_ifs <;> simp only <;> omega
  have h1 := (readable_mark (D := D) (p.unused q).1).mono hu.le
  have h2 := (Readable.coin (D := D) hu).comp (fun t => decide (t = (p.unused q).2))
  exact Readable.of_eq (h1.comp₂ h2 history) (fun _ _ => rfl)

omit [Fintype J] in
theorem readable_initial (p : D.Doubled j) (q : D.Profile p.i) (pad : Fin 3) :
    D.Readable (D.ht p.i) (fun x s => p.initialSymbol q x s pad) := by
  cases q with
  | double h => exact Readable.of_eq (readable_historySymbol p h) (fun _ _ => rfl)
  | empty _ => exact Readable.const pad
  | single _ => exact Readable.const pad

omit [Fintype J] in
theorem readable_first (p : D.Profile j) (Fm : D.Family) (a : Fin 3) :
    D.Readable (D.ht j) (fun x s => p.first Fm x s a) := by
  cases p with
  | double h =>
    exact Readable.of_eq ((readable_initial h (Fm h.i) a).mono h.top.le) (fun _ _ => rfl)
  | empty _ => exact Readable.const a
  | single _ => exact Readable.const a

omit [Fintype J] in
theorem readable_next (p : D.Profile j) (Fm : D.Family) (a : Fin 3) :
    D.Readable (D.ht j) (fun x s => p.next Fm x s a) := by
  cases p with
  | double h =>
    exact Readable.of_eq ((readable_first (Fm h.i) Fm a).mono h.top.le) (fun _ _ => rfl)
  | empty _ => exact Readable.const a
  | single _ => exact Readable.const a

theorem readable_ledger (p : D.Profile j) (Fm : D.Family) (a : Fin 3) (b : Bool) :
    D.Readable (D.ht j + 1) (fun x s => p.ledger Fm x s a b) := by
  have h1 := readable_addr p
  have h2 := readable_item p
  have h3 := (readable_first p Fm a).mono (Nat.le_succ _)
  have h4 := (readable_next p Fm a).mono (Nat.le_succ _)
  exact Readable.of_eq (((h1.comp₂ h2 Prod.mk).comp₂ (h3.comp₂ h4 Prod.mk) Prod.mk).comp
    (fun q => fullValue (state q.1.1) (rightBit q.1.1) (p.zero ^^ b) q.1.2 q.2.1 q.2.2))
    (fun _ _ => rfl)

end Profiles

section Sources
variable (Z : D.Family)

theorem readable_booked (k : J) (b : Bool) :
    D.Readable (D.ht k + 1) (fun x s => booked Z k b x s) := by
  have h := Readable.pi (f := fun x s (i : Fin 3) => (Z k).ledger Z x s i b)
    (fun i => readable_ledger (Z k) Z i b)
  exact Readable.of_eq (h.comp (fun g => padding (fun i => ((g i : ℤ) : ℝ)/(unit:ℝ))/4))
    (fun _ _ => rfl)

omit [Fintype J] in
theorem readable_floorCharge (k : J) (b : Bool) :
    D.Readable (D.ht k + 1) (D.floorCharge k b) :=
  Readable.of_eq ((readable_symbol (D := D) k b).comp
    (fun t => ((fundedFloor t : ℤ) : ℝ)/(unit:ℝ))) (fun _ _ => rfl)

theorem readable_extendFee {n : ℕ} (k : J) (b C : Bool) {g cap : Draw J A} (t : ℝ)
    (hg : D.Readable n g) (hcap : D.Readable n cap) :
    D.Readable n (D.extendFee k b C g cap t) :=
  Readable.of_eq ((hg.comp₂ hcap Prod.mk).comp (fun q => q.1 +
    ((t - D.stageMean k b C false g)/(D.stageMean k b C false cap - D.stageMean k b C false g)) *
      (q.2 - q.1))) (fun _ _ => rfl)

/-- The slot source at a slot of `i`, computed from floors readable at their owners, reads only
the level of `i` and the levels below. -/
theorem readable_slotSourceF {fl : J → Bool → Draw J A}
    (hfl : ∀ k b, D.Readable (D.ht k + 1) (fl k b)) (i : J) (b : Bool) :
    D.Readable (D.ht i + 1) (slotSourceF Z fl i b) := by
  have hs := Readable.coin (D := D) (n := D.ht i + 1) (Nat.lt_succ_self (D.ht i))
  have hm := (readable_mark (D := D) i).mono (Nat.le_succ _)
  have hit := readable_item (Z i)
  have hbk := readable_booked Z i b
  have hfc := readable_floorCharge (D := D) i b
  have hf := hfl i b
  have ht := hs.comp₂ (hm.comp₂ (hit.comp₂ (hbk.comp₂ (hfc.comp₂ hf Prod.mk) Prod.mk) Prod.mk)
    Prod.mk) Prod.mk
  exact Readable.of_eq (ht.comp (fun q =>
    if q.1 = b then (0:ℝ)
    else if q.2.1 = 0 ∧ number (Z i).code = 100 ∧ q.2.2.1.key = 33 then 1
    else min 1 (max 0 (q.2.2.2.1 - q.2.2.2.2.1 + (if q.2.1 = 0 then q.2.2.2.2.2 else 0)) / (5/6))))
    (fun _ _ => rfl)

end Sources

section Levels
/-! ## The events of `EventCoverPlan` are readable at the owner that must cover them

For a regular system, every singleton and triple event of an owner `j` reads only owners strictly
below `j`, and every shared-pair event of `j` and `k` reads only owners strictly below the higher
of the two. So `NeedsReadable` does not obstruct the event cover: a need readable at its owner can
see every event it has to pay for (pair events at the owner that sees them). -/

omit [Fintype J] in
theorem top_add_below {a b : A} {k : ℕ} (ha : D.Top k a) (hb : D.Below k b) :
    D.Top k (a + b) :=
  ⟨fun l hl => by rw [map_add, ha.1 l hl, hb l (by omega), add_zero],
   by rw [map_add, ha.2, hb k le_rfl, add_zero]⟩

omit [Fintype J] in
theorem value_below_of_lt {m : J} (d : Bool) {n : ℕ} (h : D.ht m < n) :
    D.Below n (D.value m d) :=
  fun t ht => (D.top m d).1 t (by omega)

/-- A singleton event of `j` reads only owners below `j`: the ordinary row cannot share the top of
the slot, by regularity. -/
theorem single_level (reg : D.Regular) (hh : D.Distinct) {j i : J} {b : Bool} {a : A}
    (ha : D.Ordinary a) (ns : ¬ D.slotRow a) (eq : D.mark j = D.value i b + a) :
    D.ht i < D.ht j := by
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, add_zero] at eq
    exact hh.sep j i b eq
  obtain ⟨t, ht⟩ := reg.complete a ha0
  obtain ⟨u, hu⟩ := ha
  have hne : t ≠ D.ht i := by
    intro e
    subst e
    obtain ⟨b', hb'⟩ := reg.only i u (by rw [hu]; exact ht)
    exact ns ⟨i, b', hu.symm.trans hb'⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb : D.Below (D.ht i) a := fun l hl => ht.1 l (by omega)
    have T := top_add_below (D.top i b) hb
    rw [← eq] at T
    exact D.lower_top T (D.mark_lower j)
  · have T := top_add_below ht (value_below_of_lt (D := D) b hgt)
    rw [add_comm, ← eq] at T
    have := D.lower_top T (D.mark_lower j)
    omega

/-- A triple event of `j` reads only owners below `j`. -/
theorem triple_level {j i k l : J} {b c e : Bool} (h1 : i ≠ k) (h2 : i ≠ l) (h3 : k ≠ l)
    (eq : D.mark j = D.value i b + (D.value k c + D.value l e)) :
    D.ht i < D.ht j ∧ D.ht k < D.ht j ∧ D.ht l < D.ht j := by
  have hik : D.ht i ≠ D.ht k := fun h => h1 (D.inj h)
  have hil : D.ht i ≠ D.ht l := fun h => h2 (D.inj h)
  have hkl : D.ht k ≠ D.ht l := fun h => h3 (D.inj h)
  by_cases hi : D.ht k < D.ht i ∧ D.ht l < D.ht i
  · have T := top_add_below (D.top i b)
      (below_add (D := D) (value_below_of_lt (D := D) c hi.1) (value_below_of_lt (D := D) e hi.2))
    rw [← eq] at T
    have := D.lower_top T (D.mark_lower j)
    omega
  · by_cases hk : D.ht i < D.ht k ∧ D.ht l < D.ht k
    · have T := top_add_below (D.top k c)
        (below_add (D := D) (value_below_of_lt (D := D) b hk.1) (value_below_of_lt (D := D) e hk.2))
      rw [show D.value k c + (D.value i b + D.value l e) = D.mark j by rw [eq]; abel] at T
      have := D.lower_top T (D.mark_lower j)
      omega
    · have hl : D.ht i < D.ht l ∧ D.ht k < D.ht l := by omega
      have T := top_add_below (D.top l e)
        (below_add (D := D) (value_below_of_lt (D := D) b hl.1) (value_below_of_lt (D := D) c hl.2))
      rw [show D.value l e + (D.value i b + D.value k c) = D.mark j by rw [eq]; abel] at T
      have := D.lower_top T (D.mark_lower j)
      omega

/-- A shared-pair event of `j` and `k` reads only owners below the higher of the two. -/
theorem pair_level {j k i : J} {b : Bool}
    (eq : D.mark j = D.mark k + D.value i b) : D.ht i < D.ht j ∨ D.ht i < D.ht k := by
  by_contra hc
  push Not at hc
  have hb : D.Below (D.ht i) (D.mark j + D.mark k) :=
    below_add (D := D) (fun l hl => D.mark_lower j l (by omega)) (fun l hl => D.mark_lower k l (by omega))
  have he : D.mark j + D.mark k = D.value i b := by
    rw [eq, add_comm (D.mark k), add_assoc, double_zero, add_zero]
  rw [he] at hb
  have := D.lower_top (D.top i b) hb
  omega

omit [Fintype J] in
/-- The positive-C indicator of a slot of `i` is readable above `i`. -/
theorem readable_positiveC {i : J} {n : ℕ} (hi : D.ht i < n) (b : Bool) :
    D.Readable n (fun x s => ind (D.PositiveC x s i b)) := by
  have h1 := (readable_mark (D := D) i).mono hi.le
  have h2 := (readable_value (D := D) i b).mono hi
  have h3 := (Readable.coin (D := D) hi)
  exact Readable.of_eq ((h1.comp₂ h2 Prod.mk).comp₂ h3
    (fun q t => ind (q.1 = 0 ∧ q.2 = 0 ∧ t = b))) (fun _ _ => rfl)

end Levels

section TypeOne
/-! ## Type-one owners are protected on their identical-key panels

The plan requires a type-one need to vanish off the eligible panels (`needRange`: `need ≤
eligible`, and `eligible` is zero exactly on the identical keys 33, 44, 55, 66). This loses
nothing for the event cover: on those panels the owner is protected, so its available amount is
already one. -/

omit [Fintype J] in
theorem protected_of_identical {j : J} (p : D.Profile j)
    (hl : number p.code = 100 ∨ number p.code = 200) {x : Mask A} {s : J → Bool}
    (hk : identical (p.item x s).key = true) : p.protectedAt x s := by
  unfold Profile.protectedAt protectedPair
  left
  refine ⟨hl, ?_⟩
  have h4 := hk
  simp only [identical, Bool.or_eq_true, beq_iff_eq] at h4
  rcases h4 with ((h | h) | h) | h <;> rw [h] <;> decide

variable {Z : D.Family}

/-- A type-one owner covers any requirement up to one if its need covers it on the eligible
(non-identical) panels. -/
theorem available_type_one (w : OwnerPlan Z) {j : J} (hl : number (Z j).code = 100)
    {x : Mask A} {s : J → Bool} {r : ℝ} (hr : r ≤ 1)
    (h : identical ((Z j).item x s).key ≠ true →
      r ≤ w.need j (decide (x (D.value j true) = 0)) x s) :
    r ≤ w.available j x s := by
  unfold OwnerPlan.available
  by_cases hp : (Z j).protectedAt x s
  · simp only [hp, ↓reduceIte]
    exact hr
  · simp only [hp, ↓reduceIte]
    unfold OwnerPlan.request
    simp only [hl, ↓reduceIte]
    apply h
    intro hk
    exact hp (protected_of_identical (Z j) (Or.inl hl) hk)

/-- A type-zero owner's available amount is at least its need. -/
theorem available_type_zero (w : OwnerPlan Z) {j : J} (hl : number (Z j).code = 0)
    (x : Mask A) (s : J → Bool) : w.zeroNeed j x s ≤ w.available j x s := by
  unfold OwnerPlan.available
  by_cases hp : (Z j).protectedAt x s
  · simp only [hp, ↓reduceIte]
    exact (w.zeroRange j x s).2
  · simp only [hp, ↓reduceIte]
    unfold OwnerPlan.request
    simp only [hl, ↓reduceIte]
    exact le_rfl

end TypeOne

section EasyFields
/-! ## Two fields of the plan that are immediate for particular numbers

The type-one numbers trade the need budget (`refill`) against the loss, gain and source
requirements. With `τ = 0` the `loss` field is the uniform collapse cap; with `β = 0` the B source
mean `takeB` vanishes, so `meanB` holds for any nonnegative excess. -/

theorem stageMean_nonneg (j : J) (b C pos : Bool) {f : Draw J A} (h : ∀ x s, 0 ≤ f x s) :
    0 ≤ D.stageMean j b C pos f := by
  unfold stageMean
  have hm := D.mean_mono (f := fun _ _ => (0:ℝ))
    (g := fun x s => D.stage j b C pos x s * f x s)
    (fun x s => mul_nonneg (by unfold stage; exact ind_nonneg _) (h x s))
  have h0 : D.mean (fun _ _ => (0:ℝ)) = 0 := by
    have := D.mean_mul 0 (fun _ _ => (0:ℝ))
    simpa using this
  linarith

theorem rates_c_single {j : J} (q : D.SinglePair j) (hp : ¬ D.pairedChild j) :
    ((Profile.single q).rates.c : ℝ) = 1/16 := by
  have hc := code_single (D := D) q hp
  simp only [Profile.rates, Rates.ofLayout, Rates.data] at hc ⊢
  rw [hc]
  norm_num

/-- With `τ = 0` the type-one `loss` field is the uniform collapse cap `collapse ≤ 1/16`. -/
theorem loss_of_tau_zero (hh : D.Distinct) (reg : D.Regular) {j : J} (q : D.SinglePair j)
    (hp : ¬ D.pairedChild j) (u : Totals) (hτ : u.τ = 0) :
    D.collapse j ≤ ((Profile.single q).rates.c:ℝ) - u.τ/(4*16384*T) := by
  rw [rates_c_single q hp, hτ, zero_div, sub_zero]
  exact D.uniform_cap hh reg.complete j

/-- With `β = 0` the B source requirement vanishes. -/
theorem meanB_of_beta_zero (u : Totals) (hβ : u.β = 0) (j : J) (b C : Bool) {X : Draw J A}
    (hX : ∀ x s, 0 ≤ X x s) : u.takeB ≤ D.stageMean j b C false X := by
  have h0 : u.takeB = 0 := by simp [Totals.takeB, hβ]
  rw [h0]
  exact stageMean_nonneg j b C false hX

end EasyFields

section Canonical
/-! ## Canonical needs: the event cover from readable requirements

The *requirement* of an owner is one on its triple events and on the shared pairs it pays, and
one-half on its singleton events. A shared pair is paid by the owner that sees its slot
(`ht i < ht j`), the higher one when both do (`pays_or`). The requirement is readable at its owner
(`readable_requirement`), so needs built from it satisfy `NeedsReadable`, hence `EarlyBounds`; and
needs that dominate it give `EventCoverPlan`, provided the owners of layouts other than `000` and
`100` are protected wherever they have a positive requirement (`eventCoverPlan_of_requirement`).
What then remains of the event cover is exactly the budgets of these needs. -/

/-- The singleton events of `j`. -/
def SingleEvent (D : System I J A) (x : Mask A) (s : J → Bool) (j : J) : Prop :=
  x (D.mark j) = 0 ∧ ∃ i b a, D.Ordinary a ∧ ¬ D.slotRow a ∧ D.mark j = D.value i b + a ∧
    D.PositiveC x s i b

/-- The triple events of `j`. -/
def TripleEvent (D : System I J A) (x : Mask A) (s : J → Bool) (j : J) : Prop :=
  x (D.mark j) = 0 ∧ ∃ i k l b c e, i ≠ k ∧ i ≠ l ∧ k ≠ l ∧
    D.mark j = D.value i b + (D.value k c + D.value l e) ∧
    x (D.mark i) = 0 ∧ x (D.mark k) = 0 ∧ x (D.mark l) = 0 ∧
    Even (pop (decide (s i = b)) + pop (decide (s k = c)) + pop (decide (s l = e)))

/-- The shared pairs that `j` pays: `j` sees the slot, and if the partner sees it too then the
partner is lower. -/
def PaidPair (D : System I J A) (x : Mask A) (s : J → Bool) (j : J) : Prop :=
  x (D.mark j) = 0 ∧ ∃ k i b, x (D.mark k) = 0 ∧ D.mark j = D.mark k + D.value i b ∧
    D.PositiveC x s i b ∧ D.ht i < D.ht j ∧ (D.ht i < D.ht k → D.ht k < D.ht j)

/-- The canonical requirement of an owner. -/
def requirement (D : System I J A) (j : J) : Draw J A := fun x s =>
  max (ind (D.SingleEvent x s j) / 2) (max (ind (D.TripleEvent x s j)) (ind (D.PaidPair x s j)))

omit [Fintype J] in
theorem requirement_range (j : J) (x : Mask A) (s : J → Bool) :
    0 ≤ D.requirement j x s ∧ D.requirement j x s ≤ 1 := by
  have h1 := ind_nonneg (D.SingleEvent x s j)
  have h2 := ind_le_one (D.SingleEvent x s j)
  have h3 := ind_nonneg (D.TripleEvent x s j)
  have h4 := ind_le_one (D.TripleEvent x s j)
  have h5 := ind_le_one (D.PaidPair x s j)
  unfold requirement
  constructor
  · exact le_max_of_le_left (by linarith)
  · exact max_le (by linarith) (max_le h4 h5)

omit [Fintype J] in
theorem one_le_ind {P : Prop} (h : P) : (1:ℝ) ≤ ind P := by
  simp [ind, h]

theorem pays_or {x : Mask A} {s : J → Bool} {j k i : J} {b : Bool}
    (aj : x (D.mark j) = 0) (ak : x (D.mark k) = 0) (eq : D.mark j = D.mark k + D.value i b)
    (pc : D.PositiveC x s i b) : D.PaidPair x s j ∨ D.PaidPair x s k := by
  have eq' : D.mark k = D.mark j + D.value i b := by
    rw [eq, add_assoc, double_zero, add_zero]
  have hjk : j ≠ k := by
    intro e
    subst e
    have h0 : D.value i b = 0 := by
      have h : D.mark j + D.value i b = D.mark j + 0 := by rw [add_zero]; exact eq.symm
      exact add_left_cancel h
    exact one_ne_zero (((D.top i b).2).symm.trans (by rw [h0, map_zero]))
  have hne : D.ht j ≠ D.ht k := fun e => hjk (D.inj e)
  rcases pair_level (D := D) eq with hj | hk
  · by_cases hk : D.ht i < D.ht k
    · by_cases hlt : D.ht k < D.ht j
      · exact Or.inl ⟨aj, k, i, b, ak, eq, pc, hj, fun _ => hlt⟩
      · exact Or.inr ⟨ak, j, i, b, aj, eq', pc, hk, fun _ => by omega⟩
    · exact Or.inl ⟨aj, k, i, b, ak, eq, pc, hj, fun h => absurd h hk⟩
  · by_cases hj : D.ht i < D.ht j
    · by_cases hlt : D.ht k < D.ht j
      · exact Or.inl ⟨aj, k, i, b, ak, eq, pc, hj, fun _ => hlt⟩
      · exact Or.inr ⟨ak, j, i, b, aj, eq', pc, hk, fun _ => by omega⟩
    · exact Or.inr ⟨ak, j, i, b, aj, eq', pc, hk, fun h => absurd h hj⟩

omit [Fintype J] in
theorem Readable.static_and {n : ℕ} {p : Prop} {Q : Mask A → (J → Bool) → Prop}
    (h : p → D.Readable n Q) : D.Readable n (fun x s => p ∧ Q x s) := by
  by_cases hp : p
  · exact (h hp).comp (fun q => p ∧ q)
  · exact Readable.of_eq (Readable.const False) (fun x s => by simp [hp])

omit [Fintype J] in
theorem Readable.exists' {n : ℕ} {ι : Type} {P : ι → Mask A → (J → Bool) → Prop}
    (h : ∀ i, D.Readable n (P i)) : D.Readable n (fun x s => ∃ i, P i x s) :=
  ⟨fun l hl x s => congrArg Exists (funext fun i => (h i).1 l hl x s),
   fun x s s' e => congrArg Exists (funext fun i => (h i).2 x s s' e)⟩

omit [Fintype J] in
theorem readable_positive {i : J} {n : ℕ} (hi : D.ht i < n) (b : Bool) :
    D.Readable n (fun x s => D.PositiveC x s i b) := by
  have h1 := (readable_mark (D := D) i).mono hi.le
  have h2 := (readable_value (D := D) i b).mono hi
  have h3 := (Readable.coin (D := D) hi)
  exact Readable.of_eq ((h1.comp₂ h2 Prod.mk).comp₂ h3
    (fun q t => q.1 = 0 ∧ q.2 = 0 ∧ t = b)) (fun _ _ => rfl)

omit [Fintype J] in
theorem readable_markZero {i : J} {n : ℕ} (hi : D.ht i ≤ n) :
    D.Readable n (fun x (_ : J → Bool) => x (D.mark i) = 0) :=
  ((readable_mark (D := D) i).mono hi).comp (fun t => t = 0)

/-- The requirement of an owner reads only its own level and the levels below. -/
theorem readable_requirement (reg : D.Regular) (hh : D.Distinct) (j : J) :
    D.Readable (D.ht j + 1) (D.requirement j) := by
  have hmj := readable_markZero (D := D) (i := j) (Nat.le_succ _)
  have hS : D.Readable (D.ht j + 1) (fun x s => D.SingleEvent x s j) := by
    refine Readable.of_eq (hmj.comp₂ (Readable.exists' fun i => Readable.exists' fun b =>
      Readable.exists' fun a => ?_) And) (fun _ _ => rfl)
    refine Readable.static_and fun ho => Readable.static_and fun ns => Readable.static_and
      fun eq => ?_
    exact readable_positive (lt_trans (single_level reg hh ho ns eq) (Nat.lt_succ_self _)) b
  have hT : D.Readable (D.ht j + 1) (fun x s => D.TripleEvent x s j) := by
    refine Readable.of_eq (hmj.comp₂ (Readable.exists' fun i => Readable.exists' fun k =>
      Readable.exists' fun l => Readable.exists' fun b => Readable.exists' fun c =>
      Readable.exists' fun e => ?_) And) (fun _ _ => rfl)
    refine Readable.static_and fun h1 => Readable.static_and fun h2 => Readable.static_and
      fun h3 => Readable.static_and fun eq => ?_
    obtain ⟨li, lk, ll⟩ := triple_level (D := D) h1 h2 h3 eq
    have ri := readable_markZero (D := D) (i := i) (n := D.ht j + 1) (by omega)
    have rk := readable_markZero (D := D) (i := k) (n := D.ht j + 1) (by omega)
    have rl := readable_markZero (D := D) (i := l) (n := D.ht j + 1) (by omega)
    have ci := Readable.coin (D := D) (i := i) (n := D.ht j + 1) (by omega)
    have ck := Readable.coin (D := D) (i := k) (n := D.ht j + 1) (by omega)
    have cl := Readable.coin (D := D) (i := l) (n := D.ht j + 1) (by omega)
    have hc := (ci.comp₂ ck Prod.mk).comp₂ cl (fun q t =>
      Even (pop (decide (q.1 = b)) + pop (decide (q.2 = c)) + pop (decide (t = e))))
    exact Readable.of_eq (ri.comp₂ (rk.comp₂ (rl.comp₂ hc And) And) And) (fun _ _ => rfl)
  have hP : D.Readable (D.ht j + 1) (fun x s => D.PaidPair x s j) := by
    refine Readable.of_eq (hmj.comp₂ (Readable.exists' fun k => Readable.exists' fun i =>
      Readable.exists' fun b => ?_) And) (fun _ _ => rfl)
    by_cases hi : D.ht i < D.ht j
    · have hk : D.Below (D.ht j + 1) (D.mark k) ∨ ¬ D.mark j = D.mark k + D.value i b := by
        by_cases eq : D.mark j = D.mark k + D.value i b
        · left
          have eq' : D.mark k = D.mark j + D.value i b := by
            rw [eq, add_assoc, double_zero, add_zero]
          rw [eq']
          exact below_add (D := D) (fun t ht => D.mark_lower j t (by omega))
            (value_below_of_lt (D := D) b (by omega))
        · exact Or.inr eq
      rcases hk with hk | hne
      · have rk := ((Readable.mask (D := D) hk).comp (fun t => t = 0))
        have rp := readable_positive (D := D) (i := i) (n := D.ht j + 1) (by omega) b
        exact Readable.of_eq (rk.comp₂ ((Readable.const (D.mark j = D.mark k + D.value i b)).comp₂
          (rp.comp₂ (Readable.const (D.ht i < D.ht j ∧ (D.ht i < D.ht k → D.ht k < D.ht j)))
            And) And) And) (fun _ _ => rfl)
      · exact Readable.of_eq (Readable.const False) (fun x s => by simp [hne])
    · exact Readable.of_eq (Readable.const False) (fun x s => by simp [hi])
  exact Readable.of_eq ((hS.comp (fun q => ind q / 2)).comp₂ ((hT.comp ind).comp₂ (hP.comp ind)
    max) max) (fun _ _ => rfl)

variable {Z : D.Family}

theorem single_of_code {j : J} (h : number (Z j).code = 100) :
    ∃ q : D.SinglePair j, Z j = .single q ∧ ¬ D.pairedChild j := by
  generalize hz : Z j = p at h
  cases p with
  | empty no => simp [Profile.code, number] at h
  | single q =>
    by_cases hp : D.pairedChild j
    · rw [code_single_paired q hp] at h
      exact absurd h (by norm_num)
    · exact ⟨q, rfl, hp⟩
  | double P =>
    have := code_double P
    omega

theorem available_nonneg (w : OwnerPlan Z) (j : J) (x : Mask A) (s : J → Bool) :
    0 ≤ w.available j x s := by
  unfold OwnerPlan.available OwnerPlan.request
  split_ifs with hp h0 h1
  · norm_num
  · exact (w.zeroRange j x s).1
  · obtain ⟨q, hz, hq⟩ := single_of_code h1
    exact (w.needRange j q hz hq _ x s).1
  · exact le_rfl

/-- **The event cover from the canonical requirement.** Needs that dominate the requirement
(the type-one need only on its eligible panels) cover every event, provided owners of the other
layouts are protected wherever their requirement is positive. -/
theorem eventCoverPlan_of_requirement (w : OwnerPlan Z)
    (zero : ∀ j, number (Z j).code = 0 → ∀ x s, D.requirement j x s ≤ w.zeroNeed j x s)
    (one : ∀ j, number (Z j).code = 100 → ∀ x s, identical ((Z j).item x s).key ≠ true →
      D.requirement j x s ≤ w.need j (decide (x (D.value j true) = 0)) x s)
    (high : ∀ j, number (Z j).code ≠ 0 → number (Z j).code ≠ 100 → ∀ x s,
      0 < D.requirement j x s → (Z j).protectedAt x s) :
    EventCoverPlan w := by
  have avail : ∀ j x s, D.requirement j x s ≤ w.available j x s := by
    intro j x s
    have hr := requirement_range (D := D) j x s
    by_cases h0 : number (Z j).code = 0
    · exact (zero j h0 x s).trans (available_type_zero w h0 x s)
    by_cases h1 : number (Z j).code = 100
    · exact available_type_one w h1 hr.2 (one j h1 x s)
    rcases hr.1.eq_or_lt with hz | hpos
    · rw [← hz]
      exact available_nonneg w j x s
    · have hp := high j h0 h1 x s hpos
      unfold OwnerPlan.available
      simp only [hp, ↓reduceIte]
      exact hr.2
  refine ⟨?_, ?_, ?_⟩
  · intro x s j i b a act ha ns eq pc
    have hS : D.SingleEvent x s j := ⟨act, i, b, a, ha, ns, eq, pc⟩
    have h1 := one_le_ind hS
    have : 1/2 ≤ D.requirement j x s := by
      unfold requirement
      exact le_max_of_le_left (by linarith)
    exact this.trans (avail j x s)
  · intro x s j k i b aj ak eq pc
    have hj := available_nonneg w j x s
    have hk := available_nonneg w k x s
    rcases pays_or aj ak eq pc with pj | pk
    · have : 1 ≤ D.requirement j x s := by
        unfold requirement
        exact le_max_of_le_right (le_max_of_le_right (one_le_ind pj))
      linarith [avail j x s]
    · have : 1 ≤ D.requirement k x s := by
        unfold requirement
        exact le_max_of_le_right (le_max_of_le_right (one_le_ind pk))
      linarith [avail k x s]
  · intro x s j i k l b c e act h1 h2 h3 eq ai ak al ev
    have hT : D.TripleEvent x s j := ⟨act, i, k, l, b, c, e, h1, h2, h3, eq, ai, ak, al, ev⟩
    have : 1 ≤ D.requirement j x s := by
      unfold requirement
      exact le_max_of_le_right (le_max_of_le_left (one_le_ind hT))
    exact this.trans (avail j x s)

end Canonical

section Plan
variable {Z : D.Family}

/-- The plan's needs read only their owner's level and the levels below: the type-zero need of
`k` and both type-one needs of `k` are readable below `D.ht k + 1`. -/
def NeedsReadable (w : OwnerPlan Z) : Prop :=
  ∀ k, D.Readable (D.ht k + 1) (w.zeroNeed k) ∧ ∀ C, D.Readable (D.ht k + 1) (w.need k C)

variable (w : OwnerPlan Z) (hw : NeedsReadable w)
include hw

theorem readable_floor (k : J) (b : Bool) : D.Readable (D.ht k + 1) (w.floor k b) := by
  have hC : D.Readable (D.ht k + 1) (fun x (_ : J → Bool) => decide (x (D.value k b) = 0)) :=
    (readable_value (D := D) k b).comp (fun t => decide (t = 0))
  by_cases h0 : number (Z k).code = 0
  · have h := Readable.bind hC (fun c => (readable_extendFee k b c (1/2) (hw k).1
      (Readable.const 1)).comp (fun v => 5/6 * v))
    exact Readable.of_eq h (fun x s => by simp only [OwnerPlan.floor, h0, ite_true])
  · by_cases h1 : number (Z k).code = 100
    · have h := Readable.bind hC (fun c => ((readable_extendFee k b c ((w.numbers k).refill c)
        ((hw k).2 c) (readable_eligible (Z k))).comp₂ (readable_event (Z k) 33)
        (fun u v => 5/6 * (u - v))))
      exact Readable.of_eq h (fun x s => by simp [OwnerPlan.floor, h1])
    · exact Readable.of_eq (Readable.const (0:ℝ))
        (fun x s => by simp only [OwnerPlan.floor, h0, h1, ite_false])

theorem readable_src (l k : J) (c : Bool) : D.Readable (D.ht k + 1) (w.src l k c) := by
  have hX := readable_slotSourceF Z (fun k b => readable_floor w hw k b) k c
  exact Readable.of_eq (hX.comp₂ (hX.flipped l) min) (fun _ _ => rfl)

omit hw in
theorem readable_panelExcess {j : J} (p : D.Profile j) (k : ℕ) {X₀ X₁ : Draw J A} {n : ℕ}
    (hp : D.ht j + 1 ≤ n) (h₀ : D.Readable n X₀) (h₁ : D.Readable n X₁) :
    D.Readable n (panelExcess p k X₀ X₁) := by
  exact Readable.of_eq (((readable_event p k).mono hp).comp₂
    (h₀.comp₂ h₁ (fun a b => min 1 (a + b))) (· * ·)) (fun _ _ => rfl)

/-- **`EarlyBounds` for every plan whose needs read only their own level.** The parent's B
excess at a child reads only the parent's level and the levels below, all below the child. -/
theorem earlyBounds_of_readable : EarlyBounds w where
  early j P q _ _ _ := by
    apply early_of_readable
    have hi : D.ht P.i + 1 ≤ D.ht j := P.top
    have hk : D.ht q.k + 1 ≤ D.ht P.i + 1 := by have := q.below; omega
    have hii : D.ht q.i + 1 ≤ D.ht P.i + 1 := by have := q.earlier; have := q.below; omega
    have h₀ := (readable_src w hw P.i q.k q.c).mono hk
    have h₁ := (readable_src w hw P.i q.i q.b).mono hii
    exact (readable_panelExcess (Profile.single q) 33 le_rfl h₀ h₁).mono hi

end Plan

section CanonicalPlan
variable {Z : D.Family}

/-- **A plan with the canonical needs** (the requirement at type zero, and the requirement on the
eligible panels at type one) has `EarlyBounds`, and has `EventCoverPlan` as soon as the owners of
the other layouts are protected wherever their requirement is positive. What remains of the plan
data for such a plan are the two budgets of these needs, the type-one numbers with `loss` and
`gain`, and the gains of the plain and child statements. -/
theorem canonical_cover_early (reg : D.Regular) (hh : D.Distinct) (w : OwnerPlan Z)
    (hz : ∀ j, w.zeroNeed j = D.requirement j)
    (hn : ∀ j C, w.need j C = fun x s => (Z j).eligible x s * D.requirement j x s)
    (high : ∀ j, number (Z j).code ≠ 0 → number (Z j).code ≠ 100 → ∀ x s,
      0 < D.requirement j x s → (Z j).protectedAt x s) :
    EventCoverPlan w ∧ EarlyBounds w := by
  have hr : NeedsReadable w := fun j => ⟨by rw [hz j]; exact readable_requirement reg hh j,
    fun C => by
      rw [hn j C]
      exact ((readable_eligible (Z j)).comp₂ (readable_requirement reg hh j) (· * ·))⟩
  refine ⟨eventCoverPlan_of_requirement w (fun j _ x s => by rw [hz j]) (fun j _ x s hk => ?_)
    high, earlyBounds_of_readable w hr⟩
  rw [hn j]
  have he : (Z j).eligible x s = 1 := by
    simp [Profile.eligible, ind, hk]
  simp only [he, one_mul, le_refl]

end CanonicalPlan

section Shares
/-! ## Fractional shares of the shared pairs

The manuscript splits each shared pair between its two owners (`z_je`, Draft lines 6598–6725) and
takes for an owner the maximum share over its incident pair events that pass the singleton test.
`PairShares` records static shares; an owner may hold a positive share only if it sees the slot,
and the two shares of each pair add to at least one. The requirement with shares
(`requirementS`) is again readable at its owner and again gives the event cover; it is the
manuscript's `g_j` with no extra payment, so the budgets of the manuscript's `g_j` bound its
budgets. -/

/-- Static shares of the shared pairs: `σ j k i b` is the share of `j` in the pair event of `j`
and `k` through the slot `(i, b)`. -/
structure PairShares (D : System I J A) where
  σ : J → J → J → Bool → ℝ
  nonneg : ∀ j k i b, 0 ≤ σ j k i b
  le_one : ∀ j k i b, σ j k i b ≤ 1
  sees : ∀ j k i b, D.mark j = D.mark k + D.value i b → ¬ D.ht i < D.ht j → σ j k i b = 0
  cover : ∀ j k i b, D.mark j = D.mark k + D.value i b → 1 ≤ σ j k i b + σ k j i b

/-- The shared-pair event of `j` and `k` through the slot `(i, b)`. -/
def PairEventAt (D : System I J A) (x : Mask A) (s : J → Bool) (j k i : J) (b : Bool) : Prop :=
  x (D.mark j) = 0 ∧ x (D.mark k) = 0 ∧ D.mark j = D.mark k + D.value i b ∧ D.PositiveC x s i b

/-- The largest share of `j` over its pair events. -/
def pairShare (S : D.PairShares) (j : J) : Draw J A := fun x s =>
  ⨆ w : J × J × Bool, if D.PairEventAt x s j w.1 w.2.1 w.2.2 then S.σ j w.1 w.2.1 w.2.2 else 0

/-- The requirement of an owner with fractional pair shares. -/
def requirementS (S : D.PairShares) (j : J) : Draw J A := fun x s =>
  max (ind (D.SingleEvent x s j) / 2) (max (ind (D.TripleEvent x s j)) (pairShare S j x s))

variable (S : D.PairShares)

theorem pairShare_range (j : J) (x : Mask A) (s : J → Bool) :
    0 ≤ pairShare S j x s ∧ pairShare S j x s ≤ 1 := by
  unfold pairShare
  constructor
  · exact Real.iSup_nonneg fun w => by split_ifs <;> first | exact S.nonneg _ _ _ _ | exact le_rfl
  · exact Real.iSup_le (fun w => by split_ifs <;> first | exact S.le_one _ _ _ _ | norm_num)
      zero_le_one

theorem le_pairShare {j k i : J} {b : Bool} {x : Mask A} {s : J → Bool}
    (h : D.PairEventAt x s j k i b) : S.σ j k i b ≤ pairShare S j x s := by
  unfold pairShare
  have hb : BddAbove (Set.range fun w : J × J × Bool =>
      if D.PairEventAt x s j w.1 w.2.1 w.2.2 then S.σ j w.1 w.2.1 w.2.2 else 0) :=
    (Set.finite_range _).bddAbove
  have := le_ciSup hb (k, i, b)
  simpa [h] using this

theorem requirementS_range (j : J) (x : Mask A) (s : J → Bool) :
    0 ≤ requirementS S j x s ∧ requirementS S j x s ≤ 1 := by
  have h1 := ind_nonneg (D.SingleEvent x s j)
  have h2 := ind_le_one (D.SingleEvent x s j)
  have h4 := ind_le_one (D.TripleEvent x s j)
  have h5 := (pairShare_range S j x s).2
  unfold requirementS
  constructor
  · exact le_max_of_le_left (by linarith)
  · exact max_le (by linarith) (max_le h4 h5)

omit [Fintype J] in
theorem Readable.iSup {n : ℕ} {ι : Type} {f : ι → Mask A → (J → Bool) → ℝ}
    (h : ∀ i, D.Readable n (f i)) : D.Readable n (fun x s => ⨆ i, f i x s) :=
  ⟨fun l hl x s => congrArg (fun g : ι → ℝ => ⨆ i, g i) (funext fun i => (h i).1 l hl x s),
   fun x s s' e => congrArg (fun g : ι → ℝ => ⨆ i, g i) (funext fun i => (h i).2 x s s' e)⟩

theorem readable_pairShare (j : J) : D.Readable (D.ht j + 1) (pairShare S j) := by
  refine Readable.of_eq (Readable.iSup fun w : J × J × Bool => ?_) (fun _ _ => rfl)
  obtain ⟨k, i, b⟩ := w
  by_cases hz : S.σ j k i b = 0
  · exact Readable.of_eq (Readable.const (0:ℝ)) (fun x s => by simp [hz])
  by_cases eq : D.mark j = D.mark k + D.value i b
  · have hi : D.ht i < D.ht j := by
      by_contra hn
      exact hz (S.sees j k i b eq hn)
    have eq' : D.mark k = D.mark j + D.value i b := by
      rw [eq, add_assoc, double_zero, add_zero]
    have hk : D.Below (D.ht j + 1) (D.mark k) := by
      rw [eq']
      exact below_add (D := D) (fun t ht => D.mark_lower j t (by omega))
        (value_below_of_lt (D := D) b (by omega))
    have rj := readable_markZero (D := D) (i := j) (Nat.le_succ (D.ht j))
    have rk := (Readable.mask (D := D) hk).comp (fun t => t = 0)
    have rp := readable_positive (D := D) (i := i) (n := D.ht j + 1) (by omega) b
    have hev : D.Readable (D.ht j + 1) (fun x s => D.PairEventAt x s j k i b) :=
      Readable.of_eq (rj.comp₂ (rk.comp₂ ((Readable.const
        (D.mark j = D.mark k + D.value i b)).comp₂ rp And) And) And) (fun _ _ => rfl)
    exact Readable.of_eq (hev.comp (fun q => if q then S.σ j k i b else 0)) (fun _ _ => rfl)
  · exact Readable.of_eq (Readable.const (0:ℝ))
      (fun x s => by simp [PairEventAt, eq])

theorem readable_requirementS (reg : D.Regular) (hh : D.Distinct) (j : J) :
    D.Readable (D.ht j + 1) (requirementS S j) := by
  have hS : D.Readable (D.ht j + 1) (fun x s => ind (D.SingleEvent x s j) / 2) := by
    have hmj := readable_markZero (D := D) (i := j) (Nat.le_succ _)
    have hS' : D.Readable (D.ht j + 1) (fun x s => D.SingleEvent x s j) := by
      refine Readable.of_eq (hmj.comp₂ (Readable.exists' fun i => Readable.exists' fun b =>
        Readable.exists' fun a => ?_) And) (fun _ _ => rfl)
      refine Readable.static_and fun ho => Readable.static_and fun ns => Readable.static_and
        fun eq => ?_
      exact readable_positive (lt_trans (single_level reg hh ho ns eq) (Nat.lt_succ_self _)) b
    exact hS'.comp (fun q => ind q / 2)
  have hT : D.Readable (D.ht j + 1) (fun x s => ind (D.TripleEvent x s j)) := by
    have hmj := readable_markZero (D := D) (i := j) (Nat.le_succ _)
    have hT' : D.Readable (D.ht j + 1) (fun x s => D.TripleEvent x s j) := by
      refine Readable.of_eq (hmj.comp₂ (Readable.exists' fun i => Readable.exists' fun k =>
        Readable.exists' fun l => Readable.exists' fun b => Readable.exists' fun c =>
        Readable.exists' fun e => ?_) And) (fun _ _ => rfl)
      refine Readable.static_and fun h1 => Readable.static_and fun h2 => Readable.static_and
        fun h3 => Readable.static_and fun eq => ?_
      obtain ⟨li, lk, ll⟩ := triple_level (D := D) h1 h2 h3 eq
      have ri := readable_markZero (D := D) (i := i) (n := D.ht j + 1) (by omega)
      have rk := readable_markZero (D := D) (i := k) (n := D.ht j + 1) (by omega)
      have rl := readable_markZero (D := D) (i := l) (n := D.ht j + 1) (by omega)
      have ci := Readable.coin (D := D) (i := i) (n := D.ht j + 1) (by omega)
      have ck := Readable.coin (D := D) (i := k) (n := D.ht j + 1) (by omega)
      have cl := Readable.coin (D := D) (i := l) (n := D.ht j + 1) (by omega)
      have hc := (ci.comp₂ ck Prod.mk).comp₂ cl (fun q t =>
        Even (pop (decide (q.1 = b)) + pop (decide (q.2 = c)) + pop (decide (t = e))))
      exact Readable.of_eq (ri.comp₂ (rk.comp₂ (rl.comp₂ hc And) And) And) (fun _ _ => rfl)
    exact hT'.comp ind
  exact Readable.of_eq (hS.comp₂ (hT.comp₂ (readable_pairShare S j) max) max) (fun _ _ => rfl)

variable {Z : D.Family}

/-- **The event cover with fractional pair shares.** -/
theorem eventCoverPlan_of_shares (w : OwnerPlan Z)
    (zero : ∀ j, number (Z j).code = 0 → ∀ x s, requirementS S j x s ≤ w.zeroNeed j x s)
    (one : ∀ j, number (Z j).code = 100 → ∀ x s, identical ((Z j).item x s).key ≠ true →
      requirementS S j x s ≤ w.need j (decide (x (D.value j true) = 0)) x s)
    (high : ∀ j, number (Z j).code ≠ 0 → number (Z j).code ≠ 100 → ∀ x s,
      0 < requirementS S j x s → (Z j).protectedAt x s) :
    EventCoverPlan w := by
  have avail : ∀ j x s, requirementS S j x s ≤ w.available j x s := by
    intro j x s
    have hr := requirementS_range S j x s
    by_cases h0 : number (Z j).code = 0
    · exact (zero j h0 x s).trans (available_type_zero w h0 x s)
    by_cases h1 : number (Z j).code = 100
    · exact available_type_one w h1 hr.2 (one j h1 x s)
    rcases hr.1.eq_or_lt with hz | hpos
    · rw [← hz]
      exact available_nonneg w j x s
    · have hp := high j h0 h1 x s hpos
      unfold OwnerPlan.available
      simp only [hp, ↓reduceIte]
      exact hr.2
  refine ⟨?_, ?_, ?_⟩
  · intro x s j i b a act ha ns eq pc
    have hS : D.SingleEvent x s j := ⟨act, i, b, a, ha, ns, eq, pc⟩
    have h1 := one_le_ind hS
    have : 1/2 ≤ requirementS S j x s := by
      unfold requirementS
      exact le_max_of_le_left (by linarith)
    exact this.trans (avail j x s)
  · intro x s j k i b aj ak eq pc
    have eq' : D.mark k = D.mark j + D.value i b := by
      rw [eq, add_assoc, double_zero, add_zero]
    have hj : S.σ j k i b ≤ requirementS S j x s := by
      unfold requirementS
      exact le_max_of_le_right (le_max_of_le_right (le_pairShare S ⟨aj, ak, eq, pc⟩))
    have hk : S.σ k j i b ≤ requirementS S k x s := by
      unfold requirementS
      exact le_max_of_le_right (le_max_of_le_right (le_pairShare S ⟨ak, aj, eq', pc⟩))
    linarith [S.cover j k i b eq, avail j x s, avail k x s]
  · intro x s j i k l b c e act h1 h2 h3 eq ai ak al ev
    have hT : D.TripleEvent x s j := ⟨act, i, k, l, b, c, e, h1, h2, h3, eq, ai, ak, al, ev⟩
    have : 1 ≤ requirementS S j x s := by
      unfold requirementS
      exact le_max_of_le_right (le_max_of_le_left (one_le_ind hT))
    exact this.trans (avail j x s)

/-- **A plan with the canonical needs and fractional pair shares** has `EarlyBounds`, and has
`EventCoverPlan` when the owners of the other layouts are protected wherever their requirement is
positive. -/
theorem shares_cover_early (reg : D.Regular) (hh : D.Distinct) (w : OwnerPlan Z)
    (hz : ∀ j, w.zeroNeed j = requirementS S j)
    (hn : ∀ j C, w.need j C = fun x s => (Z j).eligible x s * requirementS S j x s)
    (high : ∀ j, number (Z j).code ≠ 0 → number (Z j).code ≠ 100 → ∀ x s,
      0 < requirementS S j x s → (Z j).protectedAt x s) :
    EventCoverPlan w ∧ EarlyBounds w := by
  have hr : NeedsReadable w := fun j => ⟨by rw [hz j]; exact readable_requirementS S reg hh j,
    fun C => by
      rw [hn j C]
      exact ((readable_eligible (Z j)).comp₂ (readable_requirementS S reg hh j) (· * ·))⟩
  refine ⟨eventCoverPlan_of_shares S w (fun j _ x s => by rw [hz j]) (fun j _ x s hk => ?_)
    high, earlyBounds_of_readable w hr⟩
  rw [hn j]
  have he : (Z j).eligible x s = 1 := by
    simp [Profile.eligible, ind, hk]
  simp only [he, one_mul, le_refl]

end Shares

section HighEvents
/-! ## Singleton events at represented owners

Toward the protection hypothesis `high`: in a regular system a double owner has **no** singleton
event, and the only singleton events of a singly represented owner use the opposite slot of its
upper donor. So for the owners of layouts 200 and 3xx, `high` concerns only their triple and
shared-pair events, and at layout 200 one specific singleton. -/

/-- If the mark of `j` has the top of an owner `o`, a singleton event of `j` uses a slot of `o`. -/
theorem single_slot_owner (reg : D.Regular) (hh : D.Distinct) {j i o : J} {b : Bool} {a : A}
    (ha : D.Ordinary a) (ns : ¬ D.slotRow a) (eq : D.mark j = D.value i b + a)
    (hm : D.Top (D.ht o) (D.mark j)) : i = o := by
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, add_zero] at eq
    exact hh.sep j i b eq
  obtain ⟨t, ht⟩ := reg.complete a ha0
  obtain ⟨u, hu⟩ := ha
  have notSlot : ∀ o', t = D.ht o' → False := by
    intro o' e
    subst e
    obtain ⟨b', hb'⟩ := reg.only o' u (by rw [hu]; exact ht)
    exact ns ⟨o', b', hu.symm.trans hb'⟩
  have hne : t ≠ D.ht i := fun e => notSlot i e
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb : D.Below (D.ht i) a := fun l hl => ht.1 l (by omega)
    have T := top_add_below (D.top i b) hb
    rw [← eq] at T
    exact D.inj (D.unique_top T hm)
  · have T := top_add_below ht (value_below_of_lt (D := D) b hgt)
    rw [add_comm, ← eq] at T
    exact (notSlot o (D.unique_top T hm)).elim

/-- **A double owner has no singleton event.** -/
theorem no_single_double (reg : D.Regular) (hh : D.Distinct) {j : J} (P : D.Doubled j)
    {i : J} {b : Bool} {a : A} (ha : D.Ordinary a) (ns : ¬ D.slotRow a)
    (eq : D.mark j = D.value i b + a) : False := by
  have hm : D.Top (D.ht P.i) (D.mark j) := D.repr_top P.d P.b P.lt P.left
  have hi := single_slot_owner reg hh ha ns eq hm
  rw [hi] at eq
  by_cases hb : b = P.d
  · rw [hb] at eq
    have h : D.value P.i P.d + a = D.value P.i P.d + D.value P.k P.b := eq.symm.trans P.left
    exact ns ⟨P.k, P.b, add_left_cancel h⟩
  · have hb' : b = !P.d := by
      revert hb; generalize P.d = d; cases b <;> cases d <;> decide
    rw [hb'] at eq
    have h : D.value P.i (!P.d) + a = D.value P.i (!P.d) + D.value P.l P.c :=
      eq.symm.trans P.right
    exact ns ⟨P.l, P.c, add_left_cancel h⟩

/-- **A singly represented owner's only singleton events use the opposite slot of its upper
donor.** -/
theorem single_event_slot (reg : D.Regular) (hh : D.Distinct) {j : J} (q : D.SinglePair j)
    {i : J} {b : Bool} {a : A} (ha : D.Ordinary a) (ns : ¬ D.slotRow a)
    (eq : D.mark j = D.value i b + a) : i = q.k ∧ b = !q.c := by
  have hm : D.Top (D.ht q.k) (D.mark j) :=
    D.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))
  have hi := single_slot_owner reg hh ha ns eq hm
  refine ⟨hi, ?_⟩
  rw [hi] at eq
  by_contra hb
  have hb' : b = q.c := by
    revert hb; generalize q.c = c; cases b <;> cases c <;> decide
  rw [hb'] at eq
  have h : D.value q.k q.c + a = D.value q.k q.c + D.value q.i q.b :=
    eq.symm.trans (q.pair.trans (add_comm _ _))
  exact ns ⟨q.i, q.b, add_left_cancel h⟩

end HighEvents

end Reservations.Selection.System
