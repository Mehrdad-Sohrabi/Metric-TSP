import Reservations.CategoryFourSupported

/-!
# Concrete rule at unmarked tops

At an unmarked top the manuscript uses the union of at most four
assigned positive C tests. The rules here permit any function of their
outcomes and the donor mark that vanishes when all tests fail. This
also covers zeroing the need on a nonzero own mark.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

def AssignedSingletons {Z : D.Family} (w : OwnerPlan Z) : Prop :=
  ∀ (k : J) (m : ℕ), number (Z k).code = 0 → D.Top m (D.mark k) → (∀ M : J, D.ht M ≠ m) →
    ∃ S : Finset (J × Bool), S.card ≤ 4 ∧ (∀ r ∈ S, D.ht r.1 < m) ∧
      ∃ f : F → (S → Prop) → ℝ, f 0 (fun _ => False) = 0 ∧
        ∀ x s, w.zeroNeed k x s =
          f (x (D.mark k)) (fun r => D.PositiveC x s r.val.1 r.val.2)

theorem AssignedSingletons.support {Z : D.Family} {w : OwnerPlan Z}
    (h : AssignedSingletons w) : SingletonSupport w := by
  intro k m h0 ta hm
  obtain ⟨S,hs,hlt,f,fn,fe⟩ := h k m h0 ta hm
  refine ⟨S,hs,fun r hr => (hlt r hr).trans (D.lower_top ta (D.mark_lower k)),?_⟩
  intro x s act pos
  by_contra no
  have eq : (fun r : S => D.PositiveC x s r.val.1 r.val.2) = fun _ => False := by
    funext r
    apply propext
    exact iff_false_intro (fun ht => no ⟨r.val,r.property,ht⟩)
  rw [fe,act,eq,fn] at pos
  exact lt_irrefl _ pos

theorem AssignedSingletons.readable {Z : D.Family} {w : OwnerPlan Z}
    (h : AssignedSingletons w) : UnmarkedNeed w := by
  intro k m h0 ta hm
  obtain ⟨S,_,hlt,f,_,fe⟩ := h k m h0 ta hm
  have ht : D.Readable (m+1) (fun x s (r : S) => D.PositiveC x s r.val.1 r.val.2) :=
    Readable.pi fun r => readable_positive (Nat.lt_succ_of_lt (hlt r.val r.property)) r.val.2
  exact Readable.of_eq ((Readable.mask ta.1).comp₂ ht f) fe

/-- The assignment hypothesis follows directly from a literal union rule. -/
theorem assigned_of_union {Z : D.Family} {w : OwnerPlan Z}
    (h : ∀ (k : J) (m : ℕ), number (Z k).code = 0 → D.Top m (D.mark k) → (∀ M : J, D.ht M ≠ m) →
      ∃ S : Finset (J × Bool), S.card ≤ 4 ∧ (∀ r ∈ S, D.ht r.1 < m) ∧
        ∀ x s, w.zeroNeed k x s = ind (∃ r ∈ S, D.PositiveC x s r.1 r.2)) :
    AssignedSingletons w := by
  intro k m h0 ta hm
  obtain ⟨S,hs,hlt,fe⟩ := h k m h0 ta hm
  refine ⟨S,hs,hlt,fun _ hits => ind (∃ r, hits r),by simp [ind],?_⟩
  intro x s
  rw [fe]
  apply ind_iff
  constructor
  · rintro ⟨r,hr,hp⟩
    exact ⟨⟨r,hr⟩,hp⟩
  · rintro ⟨⟨r,hr⟩,hp⟩
    exact ⟨r,hr,hp⟩

theorem meanBounds_category_four_assigned (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (ha : AssignedSingletons w)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    {m T : ℕ} (tm : D.Top m (D.mark q.k)) (ta : D.Top T (D.mark q.i))
    (hml : m < D.ht q.i) (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β = 0)
    (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  exact meanBounds_category_four_supported reg hh Z w hw hfr ha.readable ha.support
    q hpc tm ta hml hα hβ b C

end Reservations.Selection.System
