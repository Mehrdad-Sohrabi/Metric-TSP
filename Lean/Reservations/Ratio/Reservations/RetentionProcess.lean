import Reservations.NeedTable
import Reservations.SpecialKeep

/-!
# The downward retention process

The draft retains cells top-down (Draft lines 3054–3089): initially `V`, the singletons and the
root-free cells with `e(D) ≤ η` are retained; the hierarchy is then processed downwards, and a
cell that is not initially retained becomes a *special wall* when one of the retention rules holds
at it, evaluated with the present masses, which depend only on the decisions taken at the cells
above it.

Here the process is a function of an abstract rule `R : RetRule n`, which decides a cell from the
current retention predicate. `retProc base R` is defined by recursion on the cells strictly
containing a cell. When the rule is *local* (its decision at `D` reads the retention only of the
cells strictly containing `D`, `RetRule.Local`), the result is the unique self-consistent
retention (`retProc_iff`, `retProc_unique`): a cell is retained exactly when it is initially
retained or the rule holds at it **for the final retention**. The special walls are the cells
retained by the rule (`specialCells`); every one of them satisfies the rule for the final
retention (`special_rule`), and every discarded cell fails it (`discarded_rule`).

On the threshold family `η = eta z`, with a rule that depends on `z` only through the eligibility
condition `e(D) > η` (`eligibleRule`), the retention and the special walls are constant between
the breakpoints `keepBreaks` of the initial retention (`procKeep_const`, `procWalls_const`).
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap
open scoped Classical

section Process
variable {n : ℕ}

/-- A retention rule decides, from the current retention predicate, whether a cell is retained. -/
abbrev RetRule (n : ℕ) := (Finset (Fin n) → Prop) → Finset (Fin n) → Prop

/-- A rule is local when its decision at `D` reads the retention only of the cells strictly
containing `D`. -/
def RetRule.Local (R : RetRule n) : Prop :=
  ∀ (K K' : Finset (Fin n) → Prop) (D : Finset (Fin n)),
    (∀ E, D ⊂ E → (K E ↔ K' E)) → (R K D ↔ R K' D)

/-- **The downward retention process**: a cell is retained when it is initially retained or the
rule holds at it, given the decisions at the cells strictly containing it. -/
def retProc (base : Finset (Fin n) → Prop) (R : RetRule n) (D : Finset (Fin n)) : Prop :=
  base D ∨ R (fun E => if h : D ⊂ E then retProc base R E else False) D
termination_by n - D.card
decreasing_by
  have h1 := Finset.card_lt_card h
  have h2 := Finset.card_le_univ E
  rw [Fintype.card_fin] at h2
  omega

theorem retProc_unfold (base : Finset (Fin n) → Prop) (R : RetRule n) (D : Finset (Fin n)) :
    retProc base R D ↔ base D ∨ R (fun E => if D ⊂ E then retProc base R E else False) D := by
  conv_lhs => rw [retProc]
  simp only [dite_eq_ite]

variable {base : Finset (Fin n) → Prop} {R : RetRule n}

/-- **Self-consistency**: for a local rule, a cell is retained exactly when it is initially retained
or the rule holds at it for the final retention. -/
theorem retProc_iff (hR : R.Local) (D : Finset (Fin n)) :
    retProc base R D ↔ base D ∨ R (retProc base R) D := by
  rw [retProc_unfold]
  refine or_congr Iff.rfl (hR _ _ D fun E hE => ?_)
  simp [hE]

/-- The process is the only self-consistent retention. -/
theorem retProc_unique (hR : R.Local) (K : Finset (Fin n) → Prop)
    (hK : ∀ D, K D ↔ base D ∨ R K D) : K = retProc base R := by
  have key : ∀ m, ∀ D : Finset (Fin n), n - D.card = m → (K D ↔ retProc base R D) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    intro D hm
    rw [hK D,retProc_iff hR D]
    refine or_congr Iff.rfl (hR _ _ D fun E hE => ?_)
    have h1 := Finset.card_lt_card hE
    have h2 := Finset.card_le_univ E
    rw [Fintype.card_fin] at h2
    exact ih (n - E.card) (by omega) E rfl
  funext D
  exact propext (key _ D rfl)

/-- The special walls: the cells retained by the rule but not initially. -/
def specialCells (base : Finset (Fin n) → Prop) (R : RetRule n) : Finset (Finset (Fin n)) :=
  univ.filter fun D => retProc base R D ∧ ¬ base D

theorem mem_specialCells {D : Finset (Fin n)} :
    D ∈ specialCells base R ↔ retProc base R D ∧ ¬ base D := by
  unfold specialCells
  simp

/-- The final retention is the initial one together with the special walls. -/
theorem retProc_eq_special : retProc base R = fun D => base D ∨ D ∈ specialCells base R := by
  funext D
  apply propext
  constructor
  · intro h
    by_cases hb : base D
    · exact .inl hb
    · exact .inr (mem_specialCells.mpr ⟨h,hb⟩)
  · rintro (h|h)
    · exact (retProc_unfold base R D).mpr (.inl h)
    · exact (mem_specialCells.mp h).1

/-- **Every special wall satisfies the rule for the final retention.** -/
theorem special_rule (hR : R.Local) {D : Finset (Fin n)} (hD : D ∈ specialCells base R) :
    R (retProc base R) D := by
  obtain ⟨hp,hb⟩ := mem_specialCells.mp hD
  rcases (retProc_iff hR D).mp hp with h|h
  · exact absurd h hb
  · exact h

/-- **Every discarded cell fails the rule for the final retention.** -/
theorem discarded_rule (hR : R.Local) {D : Finset (Fin n)} (hD : ¬ retProc base R D) :
    ¬ base D ∧ ¬ R (retProc base R) D := by
  rw [retProc_iff hR D] at hD
  exact not_or.mp hD

/-- The rule sees a retention through the cells strictly containing the cell; the final retention
and the retention restricted to strict supersets give the same decision. -/
theorem rule_above (hR : R.Local) (D : Finset (Fin n)) :
    R (retProc base R) D ↔ R (fun E => D ⊂ E ∧ retProc base R E) D :=
  hR _ _ D fun E hE => by simp [hE]

/-- A local rule restricted by an extra condition on the cell itself stays local. -/
theorem RetRule.Local.and_cell (hR : R.Local) (P : Finset (Fin n) → Prop) :
    RetRule.Local (fun K D => P D ∧ R K D) :=
  fun K K' D h => and_congr Iff.rfl (hR K K' D h)

/-- Local rules are closed under disjunction. -/
theorem RetRule.Local.or {R₁ R₂ : RetRule n} (h₁ : R₁.Local) (h₂ : R₂.Local) :
    RetRule.Local (fun K D => R₁ K D ∨ R₂ K D) :=
  fun K K' D h => or_congr (h₁ K K' D h) (h₂ K K' D h)

/-- A rule that does not read the retention is local. -/
theorem RetRule.local_const (P : Finset (Fin n) → Prop) : RetRule.Local (fun _ D => P D) :=
  fun _ _ _ _ => Iff.rfl

/-- The special walls are not initially retained. -/
theorem special_not_base {D : Finset (Fin n)} (hD : D ∈ specialCells base R) : ¬ base D :=
  (mem_specialCells.mp hD).2

/-- Equivalent data give the same process. -/
theorem retProc_congr {base' : Finset (Fin n) → Prop} {R' : RetRule n}
    (hb : ∀ D, base D ↔ base' D) (hr : ∀ K D, R K D ↔ R' K D) :
    retProc base R = retProc base' R' := by
  have e1 : base = base' := funext fun D => propext (hb D)
  have e2 : R = R' := funext fun K => funext fun D => propext (hr K D)
  rw [e1,e2]

theorem specialCells_congr {base' : Finset (Fin n) → Prop} {R' : RetRule n}
    (hb : ∀ D, base D ↔ base' D) (hr : ∀ K D, R K D ↔ R' K D) :
    specialCells base R = specialCells base' R' := by
  have e1 : base = base' := funext fun D => propext (hb D)
  have e2 : R = R' := funext fun K => funext fun D => propext (hr K D)
  rw [e1,e2]

end Process

section Threshold
variable {n : ℕ}

/-- The rules of the draft apply only at root-free cells with `e(D) > η` (Draft line 3076). -/
def eligibleRule (x : Vec n) (root : Fin n) (η : ℝ) (R₀ : RetRule n) : RetRule n :=
  fun K D => root ∉ D ∧ 2 + η < cutSum (splitPoint x root) (Family.lift D) ∧ R₀ K D

theorem eligibleRule_local (x : Vec n) (root : Fin n) (η : ℝ) {R₀ : RetRule n} (h : R₀.Local) :
    (eligibleRule x root η R₀).Local :=
  fun K K' D hKK => and_congr Iff.rfl (and_congr Iff.rfl (h K K' D hKK))

/-- The retention at threshold `z`: the downward process from the initial retention at `η = eta z`
with the eligible rule. -/
def procKeep (x : Vec n) (root : Fin n) (R₀ : RetRule n) (z : ℝ) : Finset (Fin n) → Prop :=
  retProc (initKeep x root (Retention.eta z)) (eligibleRule x root (Retention.eta z) R₀)

/-- The special walls at threshold `z`. -/
def procWalls (x : Vec n) (root : Fin n) (R₀ : RetRule n) (z : ℝ) : Finset (Finset (Fin n)) :=
  specialCells (initKeep x root (Retention.eta z)) (eligibleRule x root (Retention.eta z) R₀)

/-- The retention at threshold `z` is the initial retention with the special walls. -/
theorem procKeep_eq (x : Vec n) (root : Fin n) (R₀ : RetRule n) (z : ℝ) :
    procKeep x root R₀ z = specKeep x root (Retention.eta z) (procWalls x root R₀ z) :=
  retProc_eq_special

theorem procKeep_top (x : Vec n) (root : Fin n) (R₀ : RetRule n) (z : ℝ) :
    procKeep x root R₀ z univ :=
  (retProc_unfold _ _ _).mpr (.inl (initKeep_top x root _))

theorem procKeep_single (x : Vec n) (root : Fin n) (R₀ : RetRule n) (z : ℝ) (v : Fin n) :
    procKeep x root R₀ z {v} :=
  (retProc_unfold _ _ _).mpr (.inl (initKeep_single x root _ v))

/-- Between breakpoints the eligibility condition `e(D) > η` does not change. -/
theorem eligible_const (x : Vec n) (root : Fin n) {z w : ℝ} (hzw : z ≤ w)
    (hfree : ∀ b ∈ keepBreaks x root, ¬ (z < b ∧ b ≤ w)) (D : Finset (Fin n)) :
    2 + Retention.eta z < cutSum (splitPoint x root) (Family.lift D) ↔
      2 + Retention.eta w < cutSum (splitPoint x root) (Family.lift D) := by
  rw [Retention.threshold,Retention.threshold]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    apply hfree (154 * (cutSum (splitPoint x root) (Family.lift D) - 2))
      (mem_image_of_mem _ (mem_univ D))
    constructor <;> linarith
  · intro h
    linarith [div_le_div_of_nonneg_right hzw (by norm_num : (0:ℝ) ≤ 154)]

/-- **Between breakpoints the retention does not change.** -/
theorem procKeep_const (x : Vec n) (root : Fin n) (R₀ : RetRule n) {z w : ℝ} (hzw : z ≤ w)
    (hfree : ∀ b ∈ keepBreaks x root, ¬ (z < b ∧ b ≤ w)) :
    procKeep x root R₀ z = procKeep x root R₀ w := by
  unfold procKeep
  refine retProc_congr (fun D => ?_) (fun K D => ?_)
  · rw [initKeep_const x root hzw hfree]
  · unfold eligibleRule
    rw [eligible_const x root hzw hfree D]

/-- **Between breakpoints the special walls do not change.** -/
theorem procWalls_const (x : Vec n) (root : Fin n) (R₀ : RetRule n) {z w : ℝ} (hzw : z ≤ w)
    (hfree : ∀ b ∈ keepBreaks x root, ¬ (z < b ∧ b ≤ w)) :
    procWalls x root R₀ z = procWalls x root R₀ w := by
  unfold procWalls
  refine specialCells_congr (fun D => ?_) (fun K D => ?_)
  · rw [initKeep_const x root hzw hfree]
  · unfold eligibleRule
    rw [eligible_const x root hzw hfree D]

/-- Every special wall at threshold `z` is root-free, has cut above `2 + η`, and satisfies the
rule for the final retention (when the rule is local). -/
theorem procWalls_rule (x : Vec n) (root : Fin n) {R₀ : RetRule n} (hR : R₀.Local) (z : ℝ)
    {D : Finset (Fin n)} (hD : D ∈ procWalls x root R₀ z) :
    root ∉ D ∧ 2 + Retention.eta z < cutSum (splitPoint x root) (Family.lift D) ∧
      R₀ (procKeep x root R₀ z) D :=
  special_rule (eligibleRule_local x root _ hR) hD

/-- Every cell that is neither initially retained nor a special wall, and is eligible, fails the
rule for the final retention. -/
theorem procKeep_discarded (x : Vec n) (root : Fin n) {R₀ : RetRule n} (hR : R₀.Local) (z : ℝ)
    {D : Finset (Fin n)} (hD : ¬ procKeep x root R₀ z D) (hr : root ∉ D)
    (he : 2 + Retention.eta z < cutSum (splitPoint x root) (Family.lift D)) :
    ¬ R₀ (procKeep x root R₀ z) D := by
  intro h
  exact (discarded_rule (eligibleRule_local x root _ hR) hD).2 ⟨hr,he,h⟩

end Threshold

end Reservations.Laminar
