import Reservations.TypeTwoPairs

/-!
# Draw-dependent pair shares

The type-1 budgets differ between the owner's states B and C (`refill C`, with `∓ ρ`), and the
manuscript meets them by splitting an edge between a type-1 owner and its type-0 partner as
`(1 ∓ η) z` according to the type-1 owner's state (Draft 6746–6747; the example after the budget
table, Draft 7181–7186, shows that the average alone can exceed the budget in B). Static shares
(`PairShares`) cannot do this. `DrawShares` lets the shares depend on the draw. It needs the two
shares to cover a pair only where the event occurs, and readability only for the shares an owner
sees (`DrawShares.Local`).

Everything built for static shares carries over:
- the event cover and `early` (`drawShares_cover_early`);
- moving the pairs off the doubles (`DrawShares.dropDouble`) and off the paired children
  (`Order.dropTwoD`);
- the remaining data (`CanonicalDataD`) and `allocations_of_canonicalD`.

`PairShares.toDraw` embeds the static shares.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

section Draw

/-- Shares of the shared pairs that may depend on the draw, such as the manuscript's split
`(1 ∓ η) z` of an edge between the states B and C of an owner: `σ j k i b x s` is the share of
`j` in the pair event of `j` and `k` through the slot `(i, b)`. The two shares need to cover the
pair only where the event occurs. -/
structure DrawShares (D : System I J A) where
  σ : J → J → J → Bool → Draw J A
  nonneg : ∀ j k i b x s, 0 ≤ σ j k i b x s
  le_one : ∀ j k i b x s, σ j k i b x s ≤ 1
  sees : ∀ j k i b, D.mark j = D.mark k + D.value i b → ¬ D.ht i < D.ht j →
    ∀ x s, σ j k i b x s = 0
  cover : ∀ x s j k i b, D.PairEventAt x s j k i b → 1 ≤ σ j k i b x s + σ k j i b x s

/-- Each share that its owner sees reads only the levels below that owner. -/
def DrawShares.Local (S : D.DrawShares) : Prop :=
  ∀ j k i b, D.mark j = D.mark k + D.value i b → D.ht i < D.ht j →
    D.Readable (D.ht j + 1) (S.σ j k i b)

/-- Static shares as draw shares. -/
def PairShares.toDraw (S : D.PairShares) : D.DrawShares where
  σ j k i b _ _ := S.σ j k i b
  nonneg j k i b _ _ := S.nonneg j k i b
  le_one j k i b _ _ := S.le_one j k i b
  sees j k i b eq h _ _ := S.sees j k i b eq h
  cover _ _ j k i b h := S.cover j k i b h.2.2.1

theorem PairShares.toDraw_local (S : D.PairShares) : S.toDraw.Local :=
  fun _ _ _ _ _ _ => Readable.const _

/-- The largest share of `j` over its pair events. -/
def pairShareD (S : D.DrawShares) (j : J) : Draw J A := fun x s =>
  ⨆ w : J × J × Bool,
    if D.PairEventAt x s j w.1 w.2.1 w.2.2 then S.σ j w.1 w.2.1 w.2.2 x s else 0

/-- The requirement of an owner with draw-dependent pair shares. -/
def requirementD (S : D.DrawShares) (j : J) : Draw J A := fun x s =>
  max (ind (D.SingleEvent x s j) / 2) (max (ind (D.TripleEvent x s j)) (pairShareD S j x s))

variable (S : D.DrawShares)

theorem pairShareD_range (j : J) (x : Mask A) (s : J → Bool) :
    0 ≤ pairShareD S j x s ∧ pairShareD S j x s ≤ 1 := by
  unfold pairShareD
  constructor
  · exact Real.iSup_nonneg fun w => by
      split_ifs <;> first | exact S.nonneg _ _ _ _ _ _ | exact le_rfl
  · exact Real.iSup_le (fun w => by split_ifs <;> first | exact S.le_one _ _ _ _ _ _ | norm_num)
      zero_le_one

theorem le_pairShareD {j k i : J} {b : Bool} {x : Mask A} {s : J → Bool}
    (h : D.PairEventAt x s j k i b) : S.σ j k i b x s ≤ pairShareD S j x s := by
  unfold pairShareD
  have hb : BddAbove (Set.range fun w : J × J × Bool =>
      if D.PairEventAt x s j w.1 w.2.1 w.2.2 then S.σ j w.1 w.2.1 w.2.2 x s else 0) :=
    (Set.finite_range _).bddAbove
  have := le_ciSup hb (k, i, b)
  simpa [h] using this

theorem requirementD_range (j : J) (x : Mask A) (s : J → Bool) :
    0 ≤ requirementD S j x s ∧ requirementD S j x s ≤ 1 := by
  have h1 := ind_nonneg (D.SingleEvent x s j)
  have h2 := ind_le_one (D.SingleEvent x s j)
  have h4 := ind_le_one (D.TripleEvent x s j)
  have h5 := (pairShareD_range S j x s).2
  unfold requirementD
  constructor
  · exact le_max_of_le_left (by linarith)
  · exact max_le (by linarith) (max_le h4 h5)

theorem readable_pairShareD (hS : S.Local) (j : J) :
    D.Readable (D.ht j + 1) (pairShareD S j) := by
  refine Readable.of_eq (Readable.iSup fun w : J × J × Bool => ?_) (fun _ _ => rfl)
  obtain ⟨k, i, b⟩ := w
  by_cases eq : D.mark j = D.mark k + D.value i b
  · by_cases hi : D.ht i < D.ht j
    · have eq' : D.mark k = D.mark j + D.value i b := by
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
      exact Readable.of_eq (hev.comp₂ (hS j k i b eq hi) (fun q t => if q then t else 0))
        (fun _ _ => rfl)
    · exact Readable.of_eq (Readable.const (0:ℝ))
        (fun x s => by simp [S.sees j k i b eq hi x s])
  · exact Readable.of_eq (Readable.const (0:ℝ))
      (fun x s => by simp [PairEventAt, eq])

theorem readable_requirementD (hS : S.Local) (reg : D.Regular) (hh : D.Distinct) (j : J) :
    D.Readable (D.ht j + 1) (requirementD S j) := by
  have hSg : D.Readable (D.ht j + 1) (fun x s => ind (D.SingleEvent x s j) / 2) := by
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
  exact Readable.of_eq (hSg.comp₂ (hT.comp₂ (readable_pairShareD S hS j) max) max)
    (fun _ _ => rfl)

variable {Z : D.Family}

/-- **The event cover with draw-dependent pair shares.** -/
theorem eventCoverPlan_of_drawShares (w : OwnerPlan Z)
    (zero : ∀ j, number (Z j).code = 0 → ∀ x s, requirementD S j x s ≤ w.zeroNeed j x s)
    (one : ∀ j, number (Z j).code = 100 → ∀ x s, identical ((Z j).item x s).key ≠ true →
      requirementD S j x s ≤ w.need j (decide (x (D.value j true) = 0)) x s)
    (high : ∀ j, number (Z j).code ≠ 0 → number (Z j).code ≠ 100 → ∀ x s,
      0 < requirementD S j x s → (Z j).protectedAt x s) :
    EventCoverPlan w := by
  have avail : ∀ j x s, requirementD S j x s ≤ w.available j x s := by
    intro j x s
    have hr := requirementD_range S j x s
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
    have hSe : D.SingleEvent x s j := ⟨act, i, b, a, ha, ns, eq, pc⟩
    have h1 := one_le_ind hSe
    have : 1/2 ≤ requirementD S j x s := by
      unfold requirementD
      exact le_max_of_le_left (by linarith)
    exact this.trans (avail j x s)
  · intro x s j k i b aj ak eq pc
    have eq' : D.mark k = D.mark j + D.value i b := by
      rw [eq, add_assoc, double_zero, add_zero]
    have hj : S.σ j k i b x s ≤ requirementD S j x s := by
      unfold requirementD
      exact le_max_of_le_right (le_max_of_le_right (le_pairShareD S ⟨aj, ak, eq, pc⟩))
    have hk : S.σ k j i b x s ≤ requirementD S k x s := by
      unfold requirementD
      exact le_max_of_le_right (le_max_of_le_right (le_pairShareD S ⟨ak, aj, eq', pc⟩))
    linarith [S.cover x s j k i b ⟨aj, ak, eq, pc⟩, avail j x s, avail k x s]
  · intro x s j i k l b c e act h1 h2 h3 eq ai ak al ev
    have hT : D.TripleEvent x s j := ⟨act, i, k, l, b, c, e, h1, h2, h3, eq, ai, ak, al, ev⟩
    have : 1 ≤ requirementD S j x s := by
      unfold requirementD
      exact le_max_of_le_right (le_max_of_le_left (one_le_ind hT))
    exact this.trans (avail j x s)

/-- **A plan with the requirements of local draw-dependent shares as needs** has `EarlyBounds`,
and has `EventCoverPlan` when the owners of the other layouts are protected wherever their
requirement is positive. -/
theorem drawShares_cover_early (hS : S.Local) (reg : D.Regular) (hh : D.Distinct)
    (w : OwnerPlan Z)
    (hz : ∀ j, w.zeroNeed j = requirementD S j)
    (hn : ∀ j C, w.need j C = fun x s => (Z j).eligible x s * requirementD S j x s)
    (high : ∀ j, number (Z j).code ≠ 0 → number (Z j).code ≠ 100 → ∀ x s,
      0 < requirementD S j x s → (Z j).protectedAt x s) :
    EventCoverPlan w ∧ EarlyBounds w := by
  have hr : NeedsReadable w := fun j => ⟨by rw [hz j]; exact readable_requirementD S hS reg hh j,
    fun C => by
      rw [hn j C]
      exact ((readable_eligible (Z j)).comp₂ (readable_requirementD S hS reg hh j) (· * ·))⟩
  refine ⟨eventCoverPlan_of_drawShares S w (fun j _ x s => by rw [hz j])
    (fun j _ x s hk => ?_) high, earlyBounds_of_readable w hr⟩
  rw [hn j]
  have he : (Z j).eligible x s = 1 := by
    simp [Profile.eligible, ind, hk]
  simp only [he, one_mul, le_refl]

end Draw


section DrawDrop

/-- Move every shared pair off the doubles, for draw-dependent shares. -/
def DrawShares.dropDouble (reg : D.Regular) (hh : D.Distinct) (S : D.DrawShares) :
    D.DrawShares where
  σ j k i b x s := if D.Double j then 0
    else if D.Double k then (if D.ht i < D.ht j then 1 else 0) else S.σ j k i b x s
  nonneg j k i b x s := by
    split_ifs <;> first | exact S.nonneg _ _ _ _ _ _ | norm_num
  le_one j k i b x s := by
    split_ifs <;> first | exact S.le_one _ _ _ _ _ _ | norm_num
  sees j k i b eq h x s := by
    by_cases hj : D.Double j
    · simp only [hj, ↓reduceIte]
    · by_cases hk : D.Double k
      · simp only [hj, hk, h, ↓reduceIte]
      · simp only [hj, hk, ↓reduceIte]
        exact S.sees j k i b eq h x s
  cover x s j k i b hev := by
    have eq := hev.2.2.1
    have eq' : D.mark k = D.mark j + D.value i b := by
      rw [eq, add_assoc, double_zero, add_zero]
    by_cases hj : D.Double j
    · obtain ⟨P⟩ := D.doubled hh hj
      have hk : ¬ D.Double k := fun hk => by
        obtain ⟨Q⟩ := D.doubled hh hk
        exact double_pair_single hh P eq Q
      have hs : D.ht i < D.ht k := double_pair_sees reg hh P eq
      norm_num [hj, hk, hs]
    · by_cases hk : D.Double k
      · obtain ⟨Q⟩ := D.doubled hh hk
        have hs : D.ht i < D.ht j := double_pair_sees reg hh Q eq'
        norm_num [hj, hk, hs]
      · simp only [hj, hk, ↓reduceIte]
        exact S.cover x s j k i b hev

theorem DrawShares.dropDouble_σ (reg : D.Regular) (hh : D.Distinct) (S : D.DrawShares)
    (j k i : J) (b : Bool) (x : Mask A) (s : J → Bool) : (S.dropDouble reg hh).σ j k i b x s =
      if D.Double j then 0
      else if D.Double k then (if D.ht i < D.ht j then 1 else 0) else S.σ j k i b x s := rfl

theorem DrawShares.dropDouble_local (reg : D.Regular) (hh : D.Distinct) {S : D.DrawShares}
    (hS : S.Local) : (S.dropDouble reg hh).Local := by
  intro j k i b eq hi
  by_cases hj : D.Double j
  · exact Readable.of_eq (Readable.const (0:ℝ))
      (fun x s => by simp [DrawShares.dropDouble_σ, hj])
  · by_cases hk : D.Double k
    · exact Readable.of_eq (Readable.const (if D.ht i < D.ht j then (1:ℝ) else 0))
        (fun x s => by simp [DrawShares.dropDouble_σ, hj, hk])
    · exact Readable.of_eq (hS j k i b eq hi)
        (fun x s => by simp [DrawShares.dropDouble_σ, hj, hk])

/-- After moving the pairs off the doubles, a double owner's requirement is zero. -/
theorem requirementD_dropDouble_double (reg : D.Regular) (hh : D.Distinct) (S : D.DrawShares)
    {j : J} (P : D.Doubled j) (x : Mask A) (s : J → Bool) :
    requirementD (S.dropDouble reg hh) j x s = 0 := by
  have hj : D.Double j := P.double
  have h1 : ¬ D.SingleEvent x s j := by
    rintro ⟨-, i, b, a, ha, ns, eq, -⟩
    exact no_single_double reg hh P ha ns eq
  have h2 : ¬ D.TripleEvent x s j := by
    rintro ⟨-, i, k, l, b, c, e, h1, h2, h3, eq, -⟩
    exact no_triple_double hh P h1 h2 h3 eq
  have h3 : pairShareD (S.dropDouble reg hh) j x s = 0 := by
    unfold pairShareD
    have : Nonempty (J × J × Bool) := ⟨(j, j, true)⟩
    have hz : ∀ w : J × J × Bool, (if D.PairEventAt x s j w.1 w.2.1 w.2.2 then
        (S.dropDouble reg hh).σ j w.1 w.2.1 w.2.2 x s else 0) = 0 := by
      intro w
      split_ifs
      · simp only [DrawShares.dropDouble_σ, hj, ↓reduceIte]
      · rfl
    simp only [hz, ciSup_const]
  simp [requirementD, ind, h1, h2, h3]

variable {Z : D.Family}

/-- The event cover and `early` with draw-dependent shares, with protection needed only at
layout 200. -/
theorem drawShares_cover_early_two (reg : D.Regular) (hh : D.Distinct) (S : D.DrawShares)
    (hS : S.Local) (w : OwnerPlan Z)
    (hz : ∀ j, w.zeroNeed j = requirementD (S.dropDouble reg hh) j)
    (hn : ∀ j C, w.need j C =
      fun x s => (Z j).eligible x s * requirementD (S.dropDouble reg hh) j x s)
    (two : ∀ j (q : D.SinglePair j), Z j = .single q → D.pairedChild j → ∀ x s,
      0 < requirementD (S.dropDouble reg hh) j x s → (Z j).protectedAt x s) :
    EventCoverPlan w ∧ EarlyBounds w := by
  refine drawShares_cover_early (S.dropDouble reg hh) (DrawShares.dropDouble_local reg hh hS)
    reg hh w hz hn ?_
  intro j h0 h1 x s hpos
  have key : ∀ p : D.Profile j, Z j = p → (Z j).protectedAt x s := by
    intro p hp
    cases p with
    | empty no => exact absurd (by rw [hp]; exact code_empty no) h0
    | single q =>
      by_cases hc : D.pairedChild j
      · exact two j q hp hc x s hpos
      · exact absurd (by rw [hp]; exact code_single q hc) h1
    | double P =>
      rw [requirementD_dropDouble_double reg hh S P x s] at hpos
      exact absurd hpos (lt_irrefl 0)
  exact key (Z j) rfl

end DrawDrop

section CanonicalDraw

/-- What remains of an owner plan once its needs are the requirements of local draw-dependent
shares (with the pairs moved off the doubles). Unlike `CanonicalData`, the shares may depend on
the draw, so an owner's share can follow the states B and C of its partner. -/
structure CanonicalDataD (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) where
  S : D.DrawShares
  loc : S.Local
  numbers : J → Totals
  zeroBudget : ∀ j (no : ¬ D.Represented (D.mark j)), Z j = .empty no →
    ∀ b C, D.stageMean j b C false (requirementD (S.dropDouble reg hh) j) ≤ 1/2
  loss : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    D.collapse j ≤ ((Profile.single q).rates.c:ℝ) - (numbers j).τ/(4*16384*T)
  gainOne : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    ((Profile.single q).rates.g:ℝ) + (numbers j).e/(4*16384*T) ≤ D.gain j
  budget : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j → ∀ b C,
    D.stageMean j b C false
      (fun x s => (Z j).eligible x s * requirementD (S.dropDouble reg hh) j x s) ≤
      (numbers j).refill C
  gain : ∀ j (p : D.Profile j), Z j = p → 200 ≤ number p.code → (p.rates.g:ℝ) ≤ D.gain j

namespace CanonicalDataD
variable {reg : D.Regular} {hh : D.Distinct} {Z : D.Family} (c : CanonicalDataD reg hh Z)

/-- The owner plan of the data. -/
def plan : OwnerPlan Z where
  zeroNeed j := requirementD (c.S.dropDouble reg hh) j
  zeroRange j x s := requirementD_range (c.S.dropDouble reg hh) j x s
  zeroBudget := c.zeroBudget
  numbers := c.numbers
  need j _ := fun x s => (Z j).eligible x s * requirementD (c.S.dropDouble reg hh) j x s
  loss := c.loss
  gainOne := c.gainOne
  needRange j q hz _ C x s := by
    have hr := requirementD_range (c.S.dropDouble reg hh) j x s
    have he0 : 0 ≤ (Z j).eligible x s := ind_nonneg _
    rw [← hz]
    exact ⟨mul_nonneg he0 hr.1, mul_le_of_le_one_right he0 hr.2⟩
  budget := c.budget
  gain := c.gain

/-- Each paired-child owner is protected wherever its need is positive. -/
def TwoProtected : Prop :=
  ∀ j (q : D.SinglePair j), Z j = .single q → D.pairedChild j → ∀ x s,
    0 < requirementD (c.S.dropDouble reg hh) j x s → (Z j).protectedAt x s

theorem cover_early (two : c.TwoProtected) : EventCoverPlan c.plan ∧ EarlyBounds c.plan :=
  drawShares_cover_early_two reg hh c.S c.loc c.plan (fun _ => rfl) (fun _ _ => rfl) two

end CanonicalDataD

end CanonicalDraw

end Reservations.Selection.System

namespace Reservations.Cover.CycleTree
open Finset TSPGap Parity Reservations.Selection.System
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace Order
variable {V I J : Type} [Fintype J] {B : Basis V I J} {s : Option I → V → F}
    {idx : J → ℕ} (o : CycleTree.Order B s idx) [Fintype (Owners B s)]

/-- Move every shared pair off the paired children, for draw-dependent shares. -/
def dropTwoD (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    (S : o.system.DrawShares) : o.system.DrawShares where
  σ j k i b x s := if o.TwoOwner j then 0
    else if o.TwoOwner k then (if o.system.ht i < o.system.ht j then 1 else 0)
    else S.σ j k i b x s
  nonneg j k i b x s := by
    split_ifs <;> first | exact S.nonneg _ _ _ _ _ _ | norm_num
  le_one j k i b x s := by
    split_ifs <;> first | exact S.le_one _ _ _ _ _ _ | norm_num
  sees j k i b eq h x s := by
    by_cases hj : o.TwoOwner j
    · simp only [hj, ↓reduceIte]
    · by_cases hk : o.TwoOwner k
      · simp only [hj, hk, h, ↓reduceIte]
      · simp only [hj, hk, ↓reduceIte]
        exact S.sees j k i b eq h x s
  cover x s' j k i b hev := by
    have eq := hev.2.2.1
    have eq' : o.system.mark k = o.system.mark j + o.system.value i b := by
      rw [eq, add_assoc, double_zero, add_zero]
    by_cases hj : o.TwoOwner j
    · obtain ⟨q⟩ := pairedSingle o hj.1 hj.2
      obtain ⟨hs, -, hk⟩ := paired_pair_partner o law reg hh q hj.1 eq
      norm_num [hj, hk, hs]
    · by_cases hk : o.TwoOwner k
      · obtain ⟨q⟩ := pairedSingle o hk.1 hk.2
        obtain ⟨hs, -, -⟩ := paired_pair_partner o law reg hh q hk.1 eq'
        norm_num [hj, hk, hs]
      · simp only [hj, hk, ↓reduceIte]
        exact S.cover x s' j k i b hev

theorem dropTwoD_σ (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    (S : o.system.DrawShares) (j k i : Owners B s) (b : Bool)
    (x : Reservations.Selection.Mask (J → F)) (s' : Owners B s → Bool) :
    (o.dropTwoD law reg hh S).σ j k i b x s' = if o.TwoOwner j then 0
      else if o.TwoOwner k then (if o.system.ht i < o.system.ht j then 1 else 0)
      else S.σ j k i b x s' := rfl

theorem dropTwoD_local (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    {S : o.system.DrawShares} (hS : S.Local) : (o.dropTwoD law reg hh S).Local := by
  intro j k i b eq hi
  by_cases hj : o.TwoOwner j
  · exact Readable.of_eq (Readable.const (0:ℝ))
      (fun x s' => by simp [dropTwoD_σ, hj])
  · by_cases hk : o.TwoOwner k
    · exact Readable.of_eq
        (Readable.const (if o.system.ht i < o.system.ht j then (1:ℝ) else 0))
        (fun x s' => by simp [dropTwoD_σ, hj, hk])
    · exact Readable.of_eq (hS j k i b eq hi) (fun x s' => by simp [dropTwoD_σ, hj, hk])

/-- After moving the pairs off the paired children and the doubles, a paired child holds no
pair share. -/
theorem pairShareD_two (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    (S : o.system.DrawShares) {j : Owners B s} (hj : o.TwoOwner j)
    (x : Reservations.Selection.Mask (J → F)) (s' : Owners B s → Bool) :
    pairShareD ((o.dropTwoD law reg hh S).dropDouble reg hh) j x s' = 0 := by
  unfold pairShareD
  have : Nonempty (Owners B s × Owners B s × Bool) := ⟨(j, j, true)⟩
  obtain ⟨q⟩ := pairedSingle o hj.1 hj.2
  have hz : ∀ w : Owners B s × Owners B s × Bool,
      (if o.system.PairEventAt x s' j w.1 w.2.1 w.2.2 then
        ((o.dropTwoD law reg hh S).dropDouble reg hh).σ j w.1 w.2.1 w.2.2 x s' else 0) = 0 := by
    intro w
    split_ifs with hev
    · obtain ⟨-, -, eq, -⟩ := hev
      have hk := (paired_pair_partner o law reg hh q hj.1 eq).2.1
      rw [DrawShares.dropDouble_σ, dropTwoD_σ]
      simp only [hj.2, hk, hj, ↓reduceIte]
    · rfl
  simp only [hz, ciSup_const]

/-- At a paired child the draw requirement is its largest pair share. -/
theorem requirementD_paired (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    (S : o.system.DrawShares) {j : Owners B s} (q : o.system.SinglePair j)
    (hp : o.system.pairedChild j) (x : Reservations.Selection.Mask (J → F))
    (s' : Owners B s → Bool) :
    requirementD S j x s' = pairShareD S j x s' := by
  have h1 : ¬ o.system.SingleEvent x s' j := by
    rintro ⟨-, i, b, a, ha, ns, eq, -⟩
    exact no_single_paired o law reg hh q hp ha ns eq
  have h2 : ¬ o.system.TripleEvent x s' j := by
    rintro ⟨-, i, k, l, b, c, e, h1, h2, h3, eq, -⟩
    exact no_triple_paired o law hh q hp h1 h2 h3 eq
  have hr := pairShareD_range S j x s'
  simp only [requirementD, Reservations.Selection.ind, h1, h2, ↓reduceIte, zero_div]
  rw [max_eq_right (le_max_of_le_right hr.1), max_eq_right hr.1]

/-- **Protection at layout 200 holds for draw data whose shares are moved off the paired
children.** -/
theorem twoProtectedD_of_dropTwo (law : o.ChildLaw) {reg : o.system.Regular}
    {hh : o.system.Distinct} {Z : o.system.Family} (c : CanonicalDataD reg hh Z)
    (S₀ : o.system.DrawShares) (hS : c.S = o.dropTwoD law reg hh S₀) : c.TwoProtected := by
  intro j q _ hp x s' hpos
  have hj : o.TwoOwner j := ⟨hp, q.single⟩
  rw [requirementD_paired o law reg hh _ q hp x s', hS, pairShareD_two o law reg hh S₀ hj x s']
    at hpos
  exact absurd hpos (lt_irrefl 0)

end Order
end Reservations.Cover.CycleTree

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Reservations.Selection.System
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {I K E : Type} [Fintype I] {G : Groups n I K} (A : Physical G E)
    [Fintype E] {f : Sides (I := I) (n := n)} {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

/-- **`Allocations` from draw data and its mean bounds**: with local draw-dependent shares moved
off the paired children and the doubles, the event cover and `early` hold outright. -/
theorem allocations_of_canonicalD
    (h : ∀ (reg : o.system.Regular) (hh : o.system.Distinct) (law : o.ChildLaw),
      ∃ (Z : o.system.Family) (S₀ : o.system.DrawShares) (c : CanonicalDataD reg hh Z),
        c.S = Order.dropTwoD o law reg hh S₀ ∧ MeanBounds c.plan) :
    A.Allocations o := by
  intro reg hh law _ _
  obtain ⟨Z, S₀, c, hS, m⟩ := h reg hh law
  have ce := c.cover_early (Order.twoProtectedD_of_dropTwo o law c S₀ hS)
  exact localAllocation_of_plan c.plan m ce.2 hh reg ce.1

end Reservations.Cover.CycleTree.Physical
