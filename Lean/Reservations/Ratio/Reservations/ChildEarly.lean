import Reservations.DrawShares

/-!
# `early` needs only the donors' needs, and only below the child

`earlyBounds_of_readable` asked every need to read only its owner's level. In fact `early` at a
double child `j` of a type-one parent reads only the sources of the parent's two donors. So it is
enough that the donors' needs read the levels below `j` (`DonorsReadable`,
`earlyBounds_of_donors`).

This matters for draw-dependent shares. A type-0 owner's share on an edge to a type-1 partner
`y` follows `y`'s state B or C (Draft 6746). That state is read at `y`'s level. The share is then
allowed whenever the owner is no donor of a type-one parent with a double child, or `y` lies
below every such child.

The manuscript instead minimizes the donors' sources over unknown neighbouring states
(Draft 7472–7475). The Lean sources use the actual floors, so this locality is what the Lean route
requires in its place.

`DrawData` is the remaining data without any locality. `allocations_of_drawData` gives
`Allocations` from such data, its mean bounds, and the donor locality of its original shares.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

section ChildLevel
variable {Z : D.Family}

/-- A slot source is readable at every level, at or above its owner, where its floor is. -/
theorem readable_slotSourceF_at {fl : J → Bool → Draw J A} (i : J) (b : Bool) {n : ℕ}
    (hn : D.ht i + 1 ≤ n) (hf : D.Readable n (fl i b)) :
    D.Readable n (slotSourceF Z fl i b) := by
  have hs := (Readable.coin (D := D) (n := D.ht i + 1) (Nat.lt_succ_self (D.ht i))).mono hn
  have hm := ((readable_mark (D := D) i).mono (Nat.le_succ _)).mono hn
  have hit := (readable_item (Z i)).mono hn
  have hbk := (readable_booked Z i b).mono hn
  have hfc := (readable_floorCharge (D := D) i b).mono hn
  have ht := hs.comp₂ (hm.comp₂ (hit.comp₂ (hbk.comp₂ (hfc.comp₂ hf Prod.mk) Prod.mk) Prod.mk)
    Prod.mk) Prod.mk
  exact Readable.of_eq (ht.comp (fun q =>
    if q.1 = b then (0:ℝ)
    else if q.2.1 = 0 ∧ number (Z i).code = 100 ∧ q.2.2.1.key = 33 then 1
    else min 1 (max 0 (q.2.2.2.1 - q.2.2.2.2.1 + (if q.2.1 = 0 then q.2.2.2.2.2 else 0)) / (5/6))))
    (fun _ _ => rfl)

/-- The plan's floor is readable at every level, at or above its owner, where its needs are. -/
theorem readable_floor_at (w : OwnerPlan Z) (k : J) (b : Bool) {n : ℕ} (hn : D.ht k + 1 ≤ n)
    (hz : D.Readable n (w.zeroNeed k)) (hc : ∀ C, D.Readable n (w.need k C)) :
    D.Readable n (w.floor k b) := by
  have hC : D.Readable n (fun x (_ : J → Bool) => decide (x (D.value k b) = 0)) :=
    ((readable_value (D := D) k b).comp (fun t => decide (t = 0))).mono hn
  by_cases h0 : number (Z k).code = 0
  · have h := Readable.bind hC (fun c => (readable_extendFee k b c (1/2) hz
      (Readable.const 1)).comp (fun v => 5/6 * v))
    exact Readable.of_eq h (fun x s => by simp only [OwnerPlan.floor, h0, ite_true])
  · by_cases h1 : number (Z k).code = 100
    · have h := Readable.bind hC (fun c => ((readable_extendFee k b c ((w.numbers k).refill c)
        (hc c) ((readable_eligible (Z k)).mono hn)).comp₂ ((readable_event (Z k) 33).mono hn)
        (fun u v => 5/6 * (u - v))))
      exact Readable.of_eq h (fun x s => by simp [OwnerPlan.floor, h1])
    · exact Readable.of_eq (Readable.const (0:ℝ))
        (fun x s => by simp only [OwnerPlan.floor, h0, h1, ite_false])

theorem readable_src_at (w : OwnerPlan Z) (l k : J) (c : Bool) {n : ℕ} (hn : D.ht k + 1 ≤ n)
    (hz : D.Readable n (w.zeroNeed k)) (hc : ∀ C, D.Readable n (w.need k C)) :
    D.Readable n (w.src l k c) := by
  have hX := readable_slotSourceF_at (Z := Z) (fl := w.floor) k c hn
    (readable_floor_at w k c hn hz hc)
  exact Readable.of_eq (hX.comp₂ (hX.flipped l) min) (fun _ _ => rfl)

/-- The needs of the donors of each type-one parent read only the levels below its double
children. -/
def DonorsReadable (w : OwnerPlan Z) : Prop :=
  ∀ j (P : D.Doubled j) (q : D.SinglePair P.i), Z j = .double P → Z P.i = .single q →
    ¬ D.pairedChild P.i → ∀ k, (k = q.k ∨ k = q.i) →
      D.Readable (D.ht j) (w.zeroNeed k) ∧ ∀ C, D.Readable (D.ht j) (w.need k C)

/-- **`EarlyBounds` when the donors' needs read only below the children.** No other need has to
be readable: only the donors of a type-one parent enter the child's test. -/
theorem earlyBounds_of_donors (w : OwnerPlan Z) (hw : DonorsReadable w) : EarlyBounds w where
  early j P q hz hq hp := by
    apply early_of_readable
    have hi : D.ht P.i + 1 ≤ D.ht j := P.top
    have hk : D.ht q.k + 1 ≤ D.ht j := by have := q.below; have := P.top; omega
    have hii : D.ht q.i + 1 ≤ D.ht j := by
      have := q.earlier; have := q.below; have := P.top; omega
    obtain ⟨z₀, c₀⟩ := hw j P q hz hq hp q.k (Or.inl rfl)
    obtain ⟨z₁, c₁⟩ := hw j P q hz hq hp q.i (Or.inr rfl)
    have h₀ := readable_src_at w P.i q.k q.c hk z₀ c₀
    have h₁ := readable_src_at w P.i q.i q.b hii z₁ c₁
    exact readable_panelExcess (Profile.single q) 33 hi h₀ h₁

end ChildLevel

section EventParts

theorem readable_singleEvent (reg : D.Regular) (hh : D.Distinct) (j : J) :
    D.Readable (D.ht j + 1) (fun x s => D.SingleEvent x s j) := by
  have hmj := readable_markZero (D := D) (i := j) (Nat.le_succ _)
  refine Readable.of_eq (hmj.comp₂ (Readable.exists' fun i => Readable.exists' fun b =>
    Readable.exists' fun a => ?_) And) (fun _ _ => rfl)
  refine Readable.static_and fun ho => Readable.static_and fun ns => Readable.static_and
    fun eq => ?_
  exact readable_positive (lt_trans (single_level reg hh ho ns eq) (Nat.lt_succ_self _)) b

theorem readable_tripleEvent (j : J) :
    D.Readable (D.ht j + 1) (fun x s => D.TripleEvent x s j) := by
  have hmj := readable_markZero (D := D) (i := j) (Nat.le_succ _)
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

/-- The largest pair share is readable at every level, at or above its owner, where the shares
its owner sees are. -/
theorem readable_pairShareD_at (S : D.DrawShares) (j : J) {n : ℕ} (hn : D.ht j + 1 ≤ n)
    (hσ : ∀ k i b, D.mark j = D.mark k + D.value i b → D.ht i < D.ht j →
      D.Readable n (S.σ j k i b)) :
    D.Readable n (pairShareD S j) := by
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
      exact Readable.of_eq ((hev.mono hn).comp₂ (hσ k i b eq hi)
        (fun q t => if q then t else 0)) (fun _ _ => rfl)
    · exact Readable.of_eq (Readable.const (0:ℝ))
        (fun x s => by simp [S.sees j k i b eq hi x s])
  · exact Readable.of_eq (Readable.const (0:ℝ))
      (fun x s => by simp [PairEventAt, eq])

theorem readable_requirementD_at (S : D.DrawShares) (reg : D.Regular) (hh : D.Distinct) (j : J)
    {n : ℕ} (hn : D.ht j + 1 ≤ n)
    (hσ : ∀ k i b, D.mark j = D.mark k + D.value i b → D.ht i < D.ht j →
      D.Readable n (S.σ j k i b)) :
    D.Readable n (requirementD S j) := by
  have h1 := ((readable_singleEvent reg hh j).comp (fun q => ind q / 2)).mono hn
  have h2 := ((readable_tripleEvent (D := D) j).comp ind).mono hn
  exact Readable.of_eq (h1.comp₂ (h2.comp₂ (readable_pairShareD_at S j hn hσ) max) max)
    (fun _ _ => rfl)

end EventParts

section DrawPlan

/-- The data of a plan with draw-dependent shares, with no locality required of the shares. -/
structure DrawData (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) where
  S : D.DrawShares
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

namespace DrawData
variable {reg : D.Regular} {hh : D.Distinct} {Z : D.Family} (c : DrawData reg hh Z)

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

/-- The shares that the donors of each type-one parent see read only below its double
children. -/
def DonorLocal : Prop :=
  ∀ j (P : D.Doubled j) (q : D.SinglePair P.i), Z j = .double P → Z P.i = .single q →
    ¬ D.pairedChild P.i → ∀ k, (k = q.k ∨ k = q.i) → ∀ y i b,
      D.mark k = D.mark y + D.value i b → D.ht i < D.ht k →
      D.Readable (D.ht j) ((c.S.dropDouble reg hh).σ k y i b)

/-- **The data's plan covers every event and satisfies `early`**, given protection at layout
200 and local shares at the donors. -/
theorem cover_early (two : c.TwoProtected) (loc : c.DonorLocal) :
    EventCoverPlan c.plan ∧ EarlyBounds c.plan := by
  refine ⟨eventCoverPlan_of_drawShares (c.S.dropDouble reg hh) c.plan (fun j _ x s => le_rfl)
    (fun j _ x s hk => ?_) ?_, earlyBounds_of_donors c.plan ?_⟩
  · show requirementD _ j x s ≤ (Z j).eligible x s * requirementD _ j x s
    have he : (Z j).eligible x s = 1 := by
      simp [Profile.eligible, ind, hk]
    rw [he, one_mul]
  · intro j h0 h1 x s hpos
    have key : ∀ p : D.Profile j, Z j = p → (Z j).protectedAt x s := by
      intro p hp
      cases p with
      | empty no => exact absurd (by rw [hp]; exact code_empty no) h0
      | single q =>
        by_cases hc : D.pairedChild j
        · exact two j q hp hc x s hpos
        · exact absurd (by rw [hp]; exact code_single q hc) h1
      | double P =>
        rw [requirementD_dropDouble_double reg hh c.S P x s] at hpos
        exact absurd hpos (lt_irrefl 0)
    exact key (Z j) rfl
  · intro j P q hz hq hp k hk
    have hlt : D.ht k + 1 ≤ D.ht j := by
      have := q.below; have := q.earlier; have := P.top
      rcases hk with rfl | rfl <;> omega
    have hr := readable_requirementD_at (c.S.dropDouble reg hh) reg hh k hlt
      (fun y i b eq hi => loc j P q hz hq hp k hk y i b eq hi)
    exact ⟨hr, fun C => ((readable_eligible (Z k)).mono hlt).comp₂ hr (· * ·)⟩

end DrawData

end DrawPlan

end Reservations.Selection.System

namespace Reservations.Cover.CycleTree
open Finset TSPGap Parity Reservations.Selection.System
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace Order
variable {V I J : Type} [Fintype J] {B : Basis V I J} {s : Option I → V → F}
    {idx : J → ℕ} (o : CycleTree.Order B s idx) [Fintype (Owners B s)]

/-- Protection at layout 200 for draw data whose shares are moved off the paired children. -/
theorem twoProtected_drawData (law : o.ChildLaw) {reg : o.system.Regular}
    {hh : o.system.Distinct} {Z : o.system.Family} (c : DrawData reg hh Z)
    (S₀ : o.system.DrawShares) (hS : c.S = o.dropTwoD law reg hh S₀) : c.TwoProtected := by
  intro j q _ hp x s' hpos
  have hj : o.TwoOwner j := ⟨hp, q.single⟩
  rw [requirementD_paired o law reg hh _ q hp x s', hS, pairShareD_two o law reg hh S₀ hj x s']
    at hpos
  exact absurd hpos (lt_irrefl 0)

/-- The donors' shares after moving the pairs read below the children when the original ones
do. -/
theorem donorLocal_drawData (law : o.ChildLaw) {reg : o.system.Regular}
    {hh : o.system.Distinct} {Z : o.system.Family} (c : DrawData reg hh Z)
    (S₀ : o.system.DrawShares) (hS : c.S = o.dropTwoD law reg hh S₀)
    (h : ∀ j (P : o.system.Doubled j) (q : o.system.SinglePair P.i), Z j = .double P →
      Z P.i = .single q → ¬ o.system.pairedChild P.i → ∀ k, (k = q.k ∨ k = q.i) → ∀ y i b,
      o.system.mark k = o.system.mark y + o.system.value i b → o.system.ht i < o.system.ht k →
      o.system.Readable (o.system.ht j) (S₀.σ k y i b)) : c.DonorLocal := by
  intro j P q hz hq hp k hk y i b eq hi
  rw [hS]
  by_cases hkd : o.system.Double k
  · exact Readable.of_eq (Readable.const (0:ℝ))
      (fun x s' => by simp [DrawShares.dropDouble_σ, hkd])
  · by_cases hyd : o.system.Double y
    · exact Readable.of_eq
        (Readable.const (if o.system.ht i < o.system.ht k then (1:ℝ) else 0))
        (fun x s' => by simp [DrawShares.dropDouble_σ, hkd, hyd])
    · by_cases hk2 : o.TwoOwner k
      · exact Readable.of_eq (Readable.const (0:ℝ))
          (fun x s' => by simp [DrawShares.dropDouble_σ, dropTwoD_σ, hkd, hyd, hk2])
      · by_cases hy2 : o.TwoOwner y
        · exact Readable.of_eq
            (Readable.const (if o.system.ht i < o.system.ht k then (1:ℝ) else 0))
            (fun x s' => by simp [DrawShares.dropDouble_σ, dropTwoD_σ, hkd, hyd, hk2, hy2])
        · exact Readable.of_eq (h j P q hz hq hp k hk y i b eq hi)
            (fun x s' => by simp [DrawShares.dropDouble_σ, dropTwoD_σ, hkd, hyd, hk2, hy2])

end Order
end Reservations.Cover.CycleTree

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Reservations.Selection.System
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {I K E : Type} [Fintype I] {G : Groups n I K} (A : Physical G E)
    [Fintype E] {f : Sides (I := I) (n := n)} {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

/-- **`Allocations` from draw data, its mean bounds, and donor-local shares.** The shares may
depend on the draw anywhere except at the donors of a type-one parent, where they need only read
the levels below its double children. -/
theorem allocations_of_drawData
    (h : ∀ (reg : o.system.Regular) (hh : o.system.Distinct) (law : o.ChildLaw),
      ∃ (Z : o.system.Family) (S₀ : o.system.DrawShares) (c : DrawData reg hh Z),
        c.S = Order.dropTwoD o law reg hh S₀ ∧
        (∀ j (P : o.system.Doubled j) (q : o.system.SinglePair P.i), Z j = .double P →
          Z P.i = .single q → ¬ o.system.pairedChild P.i → ∀ k, (k = q.k ∨ k = q.i) →
          ∀ y i b, o.system.mark k = o.system.mark y + o.system.value i b →
          o.system.ht i < o.system.ht k → o.system.Readable (o.system.ht j) (S₀.σ k y i b)) ∧
        MeanBounds c.plan) :
    A.Allocations o := by
  intro reg hh law _ _
  obtain ⟨Z, S₀, c, hS, hl, m⟩ := h reg hh law
  have ce := c.cover_early (Order.twoProtected_drawData o law c S₀ hS)
    (Order.donorLocal_drawData o law c S₀ hS hl)
  exact localAllocation_of_plan c.plan m ce.2 hh reg ce.1

end Reservations.Cover.CycleTree.Physical
