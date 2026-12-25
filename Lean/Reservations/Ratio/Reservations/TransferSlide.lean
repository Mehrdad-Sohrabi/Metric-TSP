import Reservations.NeedLocality

/-!
# Flipping one level while fixing the later owner-state bits

A raw coordinate flip can move a later slot. Correct that change in
increasing pivot order, at most once per owner, always using the
later owner's own pivot. The corrected translation still preserves
the uniform law and every test below the original pivot.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {k : ℕ}

theorem ev_translate (D : System I J A) (k n : ℕ) (lt : k < n) (f : Mask A → ℝ) :
    D.ev 0 n (fun x => f (x+D.test k)) = D.ev 0 n f := by
  have fair (l : ℕ) (x : Mask A) : D.prob 0 l x = 1/2 := by
    unfold prob
    cases D.owner l <;> simp
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [ev,ev]
    by_cases eq : k = n
    · subst n
      congr 1
      funext x
      simp only [change,fair,add_assoc,double_zero,add_zero]
      ring
    have cr : D.change 0 n (fun x => f (x + D.test k)) =
        fun x => D.change 0 n f (x + D.test k) := by
      funext x
      simp only [change,fair,add_right_comm x (D.test k) (D.test n)]
    rw [cr,ih (by omega)]

structure Shift (D : System I J A) (k : ℕ) (δ : Mask A) : Prop where
  law : ∀ f : Mask A → ℝ, D.E 0 (fun x => f (x + δ)) = D.E 0 f
  prior : ∀ {B : Type} (f : Mask A → B),
    (∀ l, k ≤ l → ∀ x, f (x + D.test l) = f x) → ∀ x, f (x + δ) = f x
  pivot : ∀ a, D.Top k a → δ a = 1
  fix : ∀ i, k < D.ht i → δ (D.value i false) = 0

theorem shift_exists (D : System I J A) (k : ℕ) (hk : k < D.n) :
    ∃ δ : Mask A, Shift D k δ := by
  have lift (n : ℕ) :
      ∃ δ : Mask A, (∀ f : Mask A → ℝ, D.E 0 (fun x => f (x + δ)) = D.E 0 f) ∧
        (∀ {B : Type} (f : Mask A → B), (∀ l, k ≤ l → ∀ x, f (x + D.test l) = f x) →
          ∀ x, f (x + δ) = f x) ∧
        (∀ a, D.Top k a → δ a = 1) ∧
        ∀ i, k < D.ht i → D.ht i < n → δ (D.value i false) = 0 := by
    induction n with
    | zero =>
      exact ⟨D.test k,ev_translate D k D.n hk,fun f h => h k le_rfl,
        fun _ p => p.2,fun _ _ l => by omega⟩
    | succ n ih =>
      obtain ⟨δ,law,prior,pivot,fix⟩ := ih
      by_cases todo : ∃ i, k < D.ht i ∧ D.ht i = n ∧ δ (D.value i false) ≠ 0
      · obtain ⟨j,lt,rfl,ne⟩ := todo
        refine ⟨δ + D.test (D.ht j),?_,?_,?_,?_⟩
        · intro f
          simp only [← add_assoc]
          exact (law (fun x => f (x + D.test (D.ht j)))).trans
            (ev_translate D (D.ht j) D.n (D.bound j) f)
        · intro B f h x
          rw [← add_assoc,h _ lt.le,prior f h]
        · intro a ha
          rw [LinearMap.add_apply,pivot _ ha,ha.1 _ lt,add_zero]
        · intro i lk le
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ le) with b|b
          · rw [LinearMap.add_apply,fix i lk b,(D.top i false).1 _ b,zero_add]
          have e := D.inj b
          subst i
          rw [LinearMap.add_apply,(D.top j false).2,(binary _).resolve_left ne]
          decide
      refine ⟨δ,law,prior,pivot,?_⟩
      intro i lt h
      by_cases e : D.ht i = n
      · exact by_contra fun no => todo ⟨i,lt,e,no⟩
      exact fix _ lt (by omega)
  obtain ⟨δ,a,b,c,d⟩ := lift D.n
  exact ⟨δ,a,b,c,fun i lt => d i lt (D.bound i)⟩

namespace Shift
variable {δ : Mask A} (h : Shift D k δ)
include h

theorem low {a : A} (ha : D.Below k a) : δ a = 0 := by
  have e := h.prior (fun x => x a)
    (fun l hl x => by rw [LinearMap.add_apply,ha l hl,add_zero]) 0
  simpa using e

theorem same {B : Type} {f : Mask A → (J → Bool) → B} (read : D.Readable k f)
    (x : Mask A) (s : J → Bool) : f (x + δ) s = f x s :=
  h.prior (fun x => f x s) (fun i lt x => read.1 i lt x s) x

theorem mean [Fintype J] (f : Draw J A) :
    D.mean (fun x s => f (x + δ) s) = D.mean f :=
  h.law (fun x => (∑ s, f x s) / samples J)
end Shift
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.shift_exists
