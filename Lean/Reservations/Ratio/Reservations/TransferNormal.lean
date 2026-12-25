import Reservations.TransferAssignment
import Reservations.TransferReductions

/-!
# Restricting the allocation tests to incident edges

The type-zero inequality is automatic at every isolated mark.
For a type-one row with n = 0 the primary count is fixed to 1024,
1408 or 1536, so an isolated owner again requires no load test.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {i j k M : J}

def incident (D : System I J A) (j : J) : Prop :=
  ∃ k, level D j = level D k ∧ linked D j k

theorem bounded_triples (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) : tripleRate D j ≤ 1 := by
  have lt := D.lower_top top (D.mark_lower j)
  have ne : j ≠ M := fun e => lt.ne (congrArg D.ht e.symm)
  let h : Draw J A := fun x _ => miss (D.mark M) x
  let f : Draw J A := fun x _ => ind (full D j x)
  have pay : D.chargeMean j h = 1/2 := by
    unfold chargeMean h
    rw [D.mean_ignore,D.fair_two hh reg.complete ne]
    norm_num
  have see (x : Mask A) (s : J → Bool) (tr : D.TripleEvent x s j) :
      x (D.mark M) = 0 := by
    obtain ⟨_,i,k,l,b,c,e,ik,il,kl,eq,ai,ak,al,_⟩ := tr
    rcases triple_top_owner ik il kl eq top with rfl|rfl|rfl <;> assumption
  have sub : D.chargeMean j (fun x s => f x s + outsideTriple D j x s) ≤
      D.chargeMean j h := by
    apply D.charge_mono
    intro x s
    by_cases hit : full D j x
    · have hm := ((full_equiv top x).mp hit).2.2
      simp [f,h,outsideTriple,hit,hm,miss,ind]
    by_cases tr : D.TripleEvent x s j
    · simp [f,h,outsideTriple,hit,tr,see x s tr,miss,ind]
    simp [f,outsideTriple,hit,tr,ind]
    exact (miss_bounds _ _).1
  rw [D.charge_add,pay,cost_full reg hh top] at sub
  unfold tripleRate
  linarith only [sub]

/-- P₀ only needs to be given for represented residuals. -/
def firstCount (q : D.SinglePair j) (raw : ℕ) : ℕ :=
  if D.Represented (row q) then raw
  else if D.height (D.mark q.k) < D.ht q.i then 1024
  else if D.ht q.i < D.height (D.mark q.k) ∧ D.Represented (D.mark q.k) then 1408
  else 1536

def localCount (Z : D.Family) (raw : J → ℕ) (j : J) : ℕ :=
  match Z j with
  | .single q => firstCount q (raw j)
  | _ => 0

theorem local_single (raw : J → ℕ) (q : D.SinglePair j) (hz : Z j = .single q) :
    localCount Z raw j = firstCount q (raw j) := by rw [localCount,hz]

theorem small_first (q : D.SinglePair j) (raw : ℕ) (un : ¬D.Represented (row q)) :
    firstCount q raw ≤ 1536 := by
  rw [firstCount,ite_eq_right un]
  split_ifs <;> decide

theorem initial (reg : D.Regular) (hh : D.Distinct) (raw : J → ℕ)
    (q : D.SinglePair j) (hz : Z j = .single q) (hp : ¬D.pairedChild j)
    (h : D.Represented (row q) → primaryCount Z j ≤ raw j) :
    primaryCount Z j ≤ localCount Z raw j := by
  rw [local_single raw q hz,firstCount]
  split
  · exact h (by assumption)
  next un =>
    split
    · exact_mod_cast bound1024 reg hh q hz hp un (by assumption)
    split
    next a => exact_mod_cast bound1408 reg hh q hz hp un a.1 a.2
    exact_mod_cast bound1536 reg hh q hz hp un

def price (q : D.SinglePair j) (p : ℕ) (C : Bool) :=
  let t := sourceTarget q p
  if C then 2555 + 2*debit q + t.α + 2*t.β - designation q
  else 1669 + t.α + 2*t.β + designation q

theorem price_floor (q : D.SinglePair j) (p : ℕ) (C : Bool) : 1669 ≤ price q p C := by
  have ha := (sourceTarget q p).alpha.1
  have hb := (sourceTarget q p).beta.1
  have hd := (debit_range q).1
  have hc := designation_range q
  unfold price
  dsimp only
  split <;> linarith only [ha,hb,hd,hc]

namespace Allocation
variable (u : Allocation Z)

theorem no_tied (no : ¬incident D j) (r : J × J × Bool) (x : Mask A) (s : J → Bool) :
    u.tied j r x s = 0 := by
  unfold tied edgeCharge
  split
  next e =>
    split
    next h => exact (no ⟨r.1,e.1.symm,linked_of h.1.2.2.1⟩).elim
    rfl
  rfl

theorem cost_clear (no : ¬incident D j) (b C : Bool) : u.costs j b C = 0 := by
  simp only [costs,stageMean,no_tied u no,mul_zero,D.mean_const,sum_const_zero]

theorem share_clear (no : ¬incident D j) (b C : Bool) : u.sharedCount j b C = 0 := by
  simp only [sharedCount,stageMean,residual,no_tied u no,ite_self,mul_zero,D.mean_const,
    sum_const_zero]

/-- The surviving numeric tests of the marked flow. -/
structure EdgeTests (raw : J → ℕ) : Prop where
  zero : ∀ j M, D.Top (D.ht M) (D.mark j) → ¬D.Represented (D.mark j) → incident D j →
    ∀ b C, 8 * tripleRate D j + u.costs j b C ≤ 8
  positive : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    D.Represented (row q) → primaryCount Z j ≤ raw j
  fit : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    (incident D j ∨ D.Represented (row q)) →
    let p := firstCount q (raw j)
    ∀ b C, (p : ℝ) + u.sharedCount j b C ≤ price q p C

theorem loads (reg : D.Regular) (hh : D.Distinct)
    {raw : J → ℕ} (h : u.EdgeTests raw) : u.Loads (localCount Z raw) where
  zero j M top no b C := by
    by_cases live : incident D j
    · exact h.zero j M top no live b C
    rw [u.cost_clear live,add_zero]
    linarith only [bounded_triples reg hh top]
  primary j q hz hp := initial reg hh raw q hz hp (h.positive j q hz hp)
  shared j q hz hp := by
    rw [local_single raw q hz]
    by_cases live : incident D j ∨ D.Represented (row q)
    · exact h.fit j q hz hp live
    push Not at live
    intro t b C
    rw [u.share_clear live.1,add_zero]
    have small : (firstCount q (raw j) : ℝ) ≤ 1536 := by
      exact_mod_cast small_first q (raw j) live.2
    exact (small.trans (by norm_num : (1536:ℝ) ≤ 1669)).trans (price_floor q _ C)
end Allocation
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.Allocation.loads
