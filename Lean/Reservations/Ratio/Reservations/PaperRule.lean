import Reservations.Selection

/-!
# The selection pass with the paper's exception tests

`Selection.lean` skips owner `j` whenever `h_j + r ∈ L` for **any** ordinary row `r`
(`Clear`). The draft (Draft 8196–8231) skips only on the specific tests:

* always when `h_j ∈ L`;
* when `R_j = 1`, a list of exclusion sets each of which lies in `L`
  (`h_m, h_j + e_m ∈ L` at a marked top `m`; agreement with a slot at `m` for unrepresented
  marks; a witness of a single representation in `L`);
* when a witness for the designation lies in `L`;
* when one of the at most two reduced opposite tests `b ∈ N_v` agrees, `h_j + b ∈ L`.

The lists come from the descending pass on the graph, so here they are data
(`PaperTests`). The optional witness drawn with probability `5/16` is not modelled.

`runR ok` is the increasing pass for an arbitrary exception rule `ok`, with the test
`h_j ∉ L` built in. The basic lemmas of `Selection.lean` that use only the shape of the pass
are re-proved for it (`runR_step` … `agreeR`). `run_eq_runR` shows that Lean's `run` is the
instance testing all rows, so the generalisation is conservative.

Unlike `Clear`, the paper's tests depend on the designation (`opp j b`, `wit j b`), so
`flip_allowed` has no analogue here, and the product rule `add_iff` holds only for rows of
the descending list `H⁺` (Draft 8234–8244), not for all rows.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop) (x : A →ₗ[F] F) (s : J → Bool)

/-- The increasing pass with exception rule `ok`: select the designated slot at `j` exactly
when the mark bit is zero, `h_j ∉ L`, and `ok` accepts the current selection. -/
def runR : ℕ → Finset I
  | 0 => ∅
  | k+1 =>
    let P := runR k
    match D.owner k with
    | none => P
    | some j => if x (D.mark j) = 0 ∧ D.mark j ∉ pins D.raw P ∧ ok j (s j) P then
        insert (D.slot j (s j)) P else P

def LR (k : ℕ) := pins D.raw (D.runR ok x s k)

def AllowedR (j : J) := x (D.mark j) = 0 ∧ D.mark j ∉ pins D.raw (D.runR ok x s (D.ht j)) ∧
  ok j (s j) (D.runR ok x s (D.ht j))

theorem runR_step (j : J) :
    D.runR ok x s (D.ht j+1) = if D.AllowedR ok x s j then
      insert (D.slot j (s j)) (D.runR ok x s (D.ht j)) else D.runR ok x s (D.ht j) := by
  rw [runR,(D.owner_eq _ _).mpr rfl]
  unfold AllowedR
  dsimp only
  split_ifs <;> rfl

theorem runR_empty {k : ℕ} (h : D.owner k = none) :
    D.runR ok x s (k+1) = D.runR ok x s k := by rw [runR,h]

theorem runR_mono : Monotone (D.runR ok x s) := by
  apply monotone_nat_of_le_succ
  intro k
  cases h : D.owner k with
  | none => rw [D.runR_empty ok x s h]
  | some j =>
    obtain rfl := (D.owner_eq k j).mp h
    rw [D.runR_step]
    split
    · exact subset_insert _ _
    · exact Subset.rfl

theorem LR_mono : Monotone (D.LR ok x s) := by
  intro k m h
  exact Submodule.span_mono (Set.image_mono (D.runR_mono ok x s h))

theorem memR_step (j : J) (a : A) :
    a ∈ D.LR ok x s (D.ht j+1) ↔ a ∈ D.LR ok x s (D.ht j) ∨
      D.AllowedR ok x s j ∧ a + D.value j (s j) ∈ D.LR ok x s (D.ht j) := by
  simp only [LR,D.runR_step]
  by_cases h : D.AllowedR ok x s j
  · simp only [h,↓reduceIte,true_and,pins,coe_insert,Set.image_insert_eq,
      Submodule.mem_span_insert']
    constructor
    · rintro ⟨b,hb⟩
      rcases binary b with rfl|rfl
      · left; simpa using hb
      · right; simpa [value] using hb
    · rintro (hm|hm)
      · exact ⟨0,by simpa using hm⟩
      · exact ⟨1,by simpa [value] using hm⟩
  · simp [h]

theorem runR_lower (k : ℕ) (i : I) (hi : i ∈ D.runR ok x s k) : D.Below k (D.raw i) := by
  induction k with
  | zero => simp [runR] at hi
  | succ k ih =>
    cases hk : D.owner k with
    | none =>
      rw [D.runR_empty ok x s hk] at hi
      exact fun t ht => ih hi t (by omega)
    | some j =>
      obtain rfl := (D.owner_eq k j).mp hk
      rw [D.runR_step] at hi
      split at hi
      · rcases mem_insert.mp hi with rfl|hi
        · exact (D.top j (s j)).1
        · exact fun t ht => ih hi t (by omega)
      · exact fun t ht => ih hi t (by omega)

theorem lowerR {k : ℕ} {a : A} (ha : a ∈ D.LR ok x s k) : D.Below k a := by
  intro t ht
  have hs : D.LR ok x s k ≤ LinearMap.ker (D.test t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact D.runR_lower ok x s k i hi t ht
  exact hs ha

theorem stableR {k m : ℕ} {a : A} (ha : D.Below k a) (hm : k ≤ m) :
    a ∈ D.LR ok x s m ↔ a ∈ D.LR ok x s k := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    cases hmu : D.owner m with
    | none => simpa only [LR,D.runR_empty ok x s hmu] using ih
    | some j =>
      obtain rfl := (D.owner_eq m j).mp hmu
      rw [D.memR_step,ih]
      refine or_iff_left ?_
      rintro ⟨_,hmem⟩
      have bad := D.lowerR ok x s hmem _ le_rfl
      rw [map_add,ha _ h,(D.top j (s j)).2,zero_add] at bad
      exact one_ne_zero bad

/-- Final membership (collapse) for the pass with rule `ok`. -/
def FallsR (a : A) : Prop := a ∈ D.LR ok x s D.n

theorem entryR (j : J) {a : A} (ha : D.Top (D.ht j) a) :
    D.FallsR ok x s a ↔ D.AllowedR ok x s j ∧ a+D.value j (s j) ∈ D.LR ok x s (D.ht j) := by
  unfold FallsR
  rw [D.stableR ok x s ha.1 (D.bound j),D.memR_step]
  refine or_iff_right ?_
  intro bad
  exact one_ne_zero (ha.2.symm.trans (D.lowerR ok x s bad _ le_rfl))

private theorem bool_otherR {b c : Bool} (h : b ≠ c) : b = !c := by
  cases b <;> cases c <;> simp_all

theorem slotR_iff (j : J) (b : Bool) :
    D.FallsR ok x s (D.value j b) ↔ D.AllowedR ok x s j ∧ s j = b := by
  rw [D.entryR ok x s j (D.top j b)]
  by_cases h : s j = b
  · simp [h,double_zero]
  · have e : s j = !b := bool_otherR h
    rw [show D.value j (s j) = D.value j (!b) by rw [e],D.partner]
    exact ⟨fun he => False.elim (he.1.2.1 he.2), fun he => False.elim (h he.2)⟩

theorem agreeR (k : ℕ) {x' : A →ₗ[F] F} {s' : J → Bool}
    (hx : ∀ j, D.ht j < k → x (D.mark j) = x' (D.mark j))
    (hs : ∀ j, D.ht j < k → s j = s' j) :
    D.runR ok x s k = D.runR ok x' s' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ih (fun j hj => hx j (by omega)) (fun j hj => hs j (by omega))
    cases hk : D.owner k with
    | none => rw [D.runR_empty ok x s hk,D.runR_empty ok x' s' hk,h]
    | some j =>
      obtain rfl := (D.owner_eq k j).mp hk
      simp only [D.runR_step,AllowedR,h,hx j (by omega),hs j (by omega)]
      congr 1

/-- Lean's pass is the instance whose rule tests every ordinary row. -/
theorem run_eq_runR (k : ℕ) :
    D.run x s k = D.runR (fun j _ P => ∀ i, D.mark j + D.raw i ∉ pins D.raw P) x s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases hk : D.owner k with
    | none => rw [D.run_empty x s hk,D.runR_empty _ x s hk,ih]
    | some j =>
      obtain rfl := (D.owner_eq k j).mp hk
      rw [D.run_step,D.runR_step,ih]
      simp only [Allowed,AllowedR,Clear,ih]
      congr 1

/-- The paper's tests at each owner (Draft 8204–8230), produced by the descending pass:
exclusion sets for `R_j`, witnesses and reduced opposite tests for each designation. -/
structure PaperTests (J₀ A₀ : Type) where
  excl : J₀ → Finset (Finset A₀)
  wit : J₀ → Bool → Finset A₀
  opp : J₀ → Bool → Finset A₀
  opp_two : ∀ j b, (opp j b).card ≤ 2

/-- The paper's exception rule: no exclusion set lies in `L`, no witness lies in `L`, and no
reduced opposite test agrees. The pass is `D.runR (D.paperRule T)`. -/
def paperRule (T : PaperTests J A) (j : J) (b : Bool) (P : Finset I) : Prop :=
  (∀ S ∈ T.excl j, ¬((S : Set A) ⊆ pins D.raw P)) ∧ (∀ w ∈ T.wit j b, w ∉ pins D.raw P) ∧
    ∀ c ∈ T.opp j b, D.mark j + c ∉ pins D.raw P

/-- What `(sig:quotient)` needs from a rule: every exception leaves the mark agreeing with an
ordinary row modulo the current span. -/
def SoundRule : Prop :=
  ∀ j b P, D.mark j ∉ pins D.raw P → ¬ ok j b P → ∃ i, D.mark j + D.raw i ∈ pins D.raw P

/-- Lean's all-rows rule is sound. -/
theorem soundRule_clear :
    D.SoundRule (fun j _ P => ∀ i, D.mark j + D.raw i ∉ pins D.raw P) := by
  intro j b P _ h
  simpa only [not_forall, not_not] using h

end System
end Reservations.Selection
