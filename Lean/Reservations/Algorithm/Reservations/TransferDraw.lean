import Reservations.TransferDonors
import Reservations.ChildEarly

/-!
# Draw-dependent shares, event coverage and child locality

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
open Signed Signed.Table
variable [Fintype J] {Z : D.Family}

section
variable (w : OwnerPlan Z)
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


end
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

theorem available_nonneg (w : OwnerPlan Z) (j : J) (x : Mask A) (s : J → Bool) :
    0 ≤ w.available j x s := by
  unfold OwnerPlan.available OwnerPlan.request
  split_ifs with hp h0 h1
  · norm_num
  · exact (w.zeroRange j x s).1
  · obtain ⟨q, hz, hq⟩ := single_of_code h1
    exact (w.needRange j q hz hq _ x s).1
  · exact le_rfl


section
variable (S : D.DrawShares)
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

end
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
    apply balanced_of_early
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
section DrawPlan

/-- The data of a plan with draw-dependent shares, with no locality required of the shares. -/
structure DrawData (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) where
  S : D.DrawShares
  numbers : J → Totals
  zeroBudget : ∀ j (no : ¬ D.Represented (D.mark j)), Z j = .empty no →
    ∀ b C, D.stageMean j b C false (requirementD (S.dropDouble reg hh) j) ≤ 1/2
  budget : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j → ∀ b C,
    D.stageMean j b C false
      (fun x s => (Z j).eligible x s * requirementD (S.dropDouble reg hh) j x s) ≤
      (numbers j).refill C

namespace DrawData
variable {reg : D.Regular} {hh : D.Distinct} {Z : D.Family} (c : DrawData reg hh Z)

/-- The owner plan of the data. -/
def plan : OwnerPlan Z where
  zeroNeed j := requirementD (c.S.dropDouble reg hh) j
  zeroRange j x s := requirementD_range (c.S.dropDouble reg hh) j x s
  zeroBudget := c.zeroBudget
  numbers := c.numbers
  need j _ := fun x s => (Z j).eligible x s * requirementD (c.S.dropDouble reg hh) j x s
  needRange j q hz _ C x s := by
    have hr := requirementD_range (c.S.dropDouble reg hh) j x s
    have he0 : 0 ≤ (Z j).eligible x s := ind_nonneg _
    rw [← hz]
    exact ⟨mul_nonneg he0 hr.1, mul_le_of_le_one_right he0 hr.2⟩
  budget := c.budget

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

theorem cover_rebates (w : OwnerPlan Z) (m : MeanBounds w) (e : EarlyBounds w)
    (hh : D.Distinct) (ec : EventCoverPlan w) : RebateSupport (statements w m e hh) where
  single x s j i b a act ha ns eq pc off := by
    have h := ec.single x s j i b a act ha ns eq pc
    rw [← statements_available w m e hh j,Reimbursement.available,ite_eq_right off] at h
    exact h
  pair x s j k i b aj ak eq pc oj ok := by
    have h := ec.pair x s j k i b aj ak eq pc
    rw [← statements_available w m e hh j,← statements_available w m e hh k,
        Reimbursement.available,Reimbursement.available,ite_eq_right oj,ite_eq_right ok] at h
    exact h
  triple x s j i k l b c f act h1 h2 h3 eq hi hk hl sign off := by
    have h := ec.triple x s j i k l b c f act h1 h2 h3 eq hi hk hl sign
    rw [← statements_available w m e hh j,Reimbursement.available,ite_eq_right off] at h
    exact h

theorem DrawData.settle {reg : D.Regular} {hh : D.Distinct} (c : DrawData reg hh Z)
    (two : c.TwoProtected) (loc : c.DonorLocal) (m : MeanBounds c.plan) :
    ∃ v : Reimbursements Z c.numbers, CreditSupport v ∧ DonorSupport v := by
  obtain ⟨ec,e⟩ := c.cover_early two loc
  exact ⟨statements c.plan m e hh,(cover_rebates c.plan m e hh ec).credit,donors _ _ _ _ reg⟩
end Transfer

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Transfer.DrawData.settle
namespace Reservations.Cover.CycleTree
open Finset TSPGap Parity Reservations.Selection.System
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

namespace Order
variable {V I J : Type} [Fintype J] {B : Basis V I J} {s : Option I → V → F}
    {idx : J → ℕ} (o : CycleTree.Order B s idx) [Fintype (Owners B s)]

/-- Protection at layout 200 for draw data whose shares are moved off the paired children. -/
theorem twoProtected_transfer (law : o.ChildLaw) {reg : o.system.Regular}
    {hh : o.system.Distinct} {Z : o.system.Family} (c : Reservations.Selection.System.Transfer.DrawData reg hh Z)
    (S₀ : o.system.DrawShares) (hS : c.S = o.dropTwoD law reg hh S₀) : c.TwoProtected := by
  intro j q _ hp x s' hpos
  have hj : o.TwoOwner j := ⟨hp, q.single⟩
  rw [requirementD_paired o law reg hh _ q hp x s', hS, pairShareD_two o law reg hh S₀ hj x s']
    at hpos
  exact absurd hpos (lt_irrefl 0)

/-- The donors' shares after moving the pairs read below the children when the original ones
do. -/
theorem donorLocal_transfer (law : o.ChildLaw) {reg : o.system.Regular}
    {hh : o.system.Distinct} {Z : o.system.Family} (c : Reservations.Selection.System.Transfer.DrawData reg hh Z)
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
