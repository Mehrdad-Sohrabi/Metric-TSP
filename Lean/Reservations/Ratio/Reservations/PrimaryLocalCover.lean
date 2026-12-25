import Reservations.PrimaryLocalCount
import Reservations.TransferThird
/-!
# Uncovered lower panels for the third primary-count reduction (§13)
Conditional on an arbitrary mask, coverage of a single representation
has probability at most one half. With a double representation, a
nonzero mark at the common upper index prevents coverage altogether.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical LocalBits Signed Signed.Table
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

theorem cover_table : ∀ a h b k : F, ∀ s t : Bool,
    let key := fun u v => 10*digit a h u + digit b k v
    protectedPair 100 (key s t) →
    if h = 0 then ¬protectedPair 100 (key (!s) t) else ¬protectedPair 100 (key s (!t)) := by
  unfold protectedPair
  decide +kernel

theorem cover_as_hundred (q : D.SinglePair j) (key : ℕ) :
    protectedPair (number (Profile.single q).code) key ↔ protectedPair 100 key := by
  by_cases h : D.pairedChild j
  · rw [code_single_paired q h]
    norm_num [protectedPair]
  rw [code_single q h]

def coverageCoin (q : D.SinglePair j) (x : Mask A) :=
  if x (D.mark q.i) = 0 then q.i else q.k

theorem opposite_uncovered (q : D.SinglePair j) (x : Mask A) (s : J → Bool)
    (h : (Profile.single q).protectedAt x s) :
    ¬ (Profile.single q).protectedAt x (flip (coverageCoin q x) s) := by
  unfold Profile.protectedAt at *
  rw [single_key,cover_as_hundred] at h
  rw [single_key,cover_as_hundred]
  unfold symbol at *
  have ht := cover_table _ _ _ _ _ _ h
  have ne : q.i ≠ q.k := fun e => q.earlier.ne (congrArg D.ht e)
  have eq (i : J) (b : Bool) : decide (flip i s i = b) = !decide (s i = b) := by
    cases b <;> cases hs : s i <;> simp [flip,hs]
  by_cases hz : x (D.mark q.i) = 0
  · rw [coverageCoin,ite_eq_left hz,eq,show flip q.i s q.k = s q.k by simp [flip,ne.symm]]
    rwa [ite_eq_left hz] at ht
  rw [coverageCoin,ite_eq_right hz,eq,show flip q.k s q.i = s q.i by simp [flip,ne]]
  rwa [ite_eq_right hz] at ht

theorem single_uncovered_mass (q : D.SinglePair j) (f : Mask A → ℝ)
    (nn : ∀ x, 0 ≤ f x) :
    D.E 0 f ≤ 2 * D.mean (fun x s => f x * ind (¬ (Profile.single q).protectedAt x s)) := by
  let g : Draw J A := fun x s => f x * ind (¬ (Profile.single q).protectedAt x s)
  let g' : Draw J A := fun x s => g x (flip (coverageCoin q x) s)
  have h : D.mean (fun x _ => f x) ≤ D.mean (fun x s => g x s + g' x s) := by
    apply D.mean_mono
    intro x s
    by_cases hit : (Profile.single q).protectedAt x s
    · simp [g',g,ind,hit,opposite_uncovered q x s hit]
    exact le_add_of_le_of_nonneg (by simp [g,ind,hit]) (mul_nonneg (nn _) (ind_nonneg _))
  have same : D.mean g' = D.mean g := by
    have he (x : Mask A) : (∑ s, g' x s) = ∑ s, g x s :=
      (flipEquiv (coverageCoin q x)).sum_comp (g x)
    simp only [mean,he]
  rw [D.mean_ignore,D.mean_add,same,← two_mul] at h
  exact h

theorem double_uncovered (p : D.Doubled j) (x : Mask A) (s : J → Bool)
    (hn : x (D.mark p.i) ≠ 0) : ¬ (Profile.double p).protectedAt x s := by
  have low : D.symbol x s p.i p.d ≤ 2 := by
    have tab : ∀ a h : F, ∀ b : Bool, h ≠ 0 → digit a h b ≤ 2 := by decide
    exact tab _ _ _ hn
  have bound (u : J) (b : Bool) : D.symbol x s u b ≤ 6 := (digit_range _ _ _).2
  have top := code_double p
  rw [Profile.protectedAt,p.labels]
  rintro (⟨h,_⟩|⟨_,h⟩)
  · omega
  simp only [doubleCovered,Bool.and_eq_true,decide_eq_true_eq] at h
  have bk := bound p.k p.b
  have bu := bound p.i (!p.d)
  have bl := bound p.l p.c
  omega

#print axioms double_uncovered
#print axioms single_uncovered_mass
end Reservations.Selection.System.Transfer
