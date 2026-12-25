import Reservations.PrimaryLocalForms
/-!
# Restoring the two high pivots to the local panel (§13)
The activity test fixes both added mask bits to the observed R.
The five orientation bits remain independent at their actual slots.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel
open Finset Parity Classical LocalBits
set_option maxHeartbeats 3700000
set_option maxRecDepth 12500
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {R : Type}

def split : (Option (Option R) → F) ≃ ((R → F) × F × F) where
  toFun x := (fun i => x (some (some i)),x none,x (some none))
  invFun v := fun z => z.elim v.2.1 (fun y => y.elim v.2.2 v.1)
  left_inv x := by
    funext i
    rcases i with _|(_|i) <;> rfl
  right_inv v := by rfl

def extend (b : (R → F) → F) (g : (R → F) → Coins → ℝ)
    (x : Option (Option R) → F) (s : Coins) :=
  let w := fun i => x (some (some i))
  if x none = b w then if x (some none) = b w then g w s else 0 else 0

theorem tally_extend [Fintype R] (b : (R → F) → F) (g : (R → F) → Coins → ℝ) :
    tally (extend b g) = tally g := by
  unfold tally
  trans ∑ z : (R → F) × F × F, ∑ s, extend b g (split.symm z) s
  · symm
    convert (split (R:=R)).symm.sum_comp (fun x => ∑ s,extend b g x s)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [Fintype.sum_prod_type]
  change (∑ u : F, ∑ v : F, ∑ s : Coins,
    if u = b w then if v = b w then g w s else 0 else 0) = _
  simp only [← ite_sum_zero, sum_ite_eq',mem_univ,ite_true]
  congr 1; ext i; simp

def indices (P : ResidualPair D (row q)) := ![q.k,q.i,P.k,P.t,P.z]
def flags (P : ResidualPair D (row q)) := ![q.c,q.b,P.d,P.e,P.f]
def coins (P : ResidualPair D (row q)) (s : J → Bool) : Coins :=
  fun i => decide (s (indices P i) = flags P i)

theorem injective (hh : D.Distinct) (P : ResidualPair D (row q))
    (lt : D.ht P.k < D.ht q.i) : Function.Injective (indices P) := by
  have h := q.earlier
  have h' := P.tk
  have h'' := P.zk
  have diff : D.ht P.t ≠ D.ht P.z := fun he => P.distinct hh (D.inj he)
  intro a c he
  have hh' := congrArg D.ht he
  fin_cases a <;> fin_cases c <;> simp [indices] at hh' ⊢ <;> omega

theorem observed [Fintype R] (reg : D.Regular) (hh : D.Distinct)
    (P : ResidualPair D (row q)) (lt : D.ht P.k < D.ht q.i) {r : R → A}
    (fr : D.Fresh r) (low : ∀ i, D.Below (D.ht q.i) (r i))
    (b : (R → F) → F) (g : (R → F) → Coins → ℝ) :
    D.mean (fun x s =>
      if x (D.value q.k q.c) = b (observe r x) then
        if x (D.value q.i q.b) = b (observe r x) then g (observe r x) (coins P s) else 0
      else 0) = tally g/((2:ℝ)^(Fintype.card R + 7)) := by
  have f := D.adjoin_fresh fr (D.top q.i q.b) (D.bound _) low
  have f' := D.adjoin_fresh f (D.top q.k q.c) (D.bound _) (by
    rintro (_|i)
    · exact value_below_of_lt _ q.earlier
    exact fun l hl => low i l (q.earlier.le.trans hl))
  have h := D.oriented_table reg.complete f' (indices P) (injective hh P lt)
    (flags P) (extend b g)
  rw [tally_extend] at h
  simp only [Fintype.card_option,Fintype.card_fin,add_assoc] at h
  exact h

#print axioms observed
end Reservations.Selection.System.Transfer.UpperPanel
