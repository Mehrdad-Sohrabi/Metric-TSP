import Reservations.TransferLoad

/-!
# Primary counts and equal-top charges

At type one the full primary union is counted before the shares.
A strict event at a lower neighbor can be omitted when that neighbor
has a guaranteed payment of its own. The remaining edges are all equal-top.
Conditional means of the primary union coincide in all four stages.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {Z : D.Family} {j i k : J} {b : Bool} {x : Mask A} {s : J → Bool}

def strict (Z : D.Family) (j : J) (x : Mask A) (s : J → Bool) :=
  ∃ k i b, level D k < level D j ∧
    D.PairEventAt x s j k i b ∧ ¬(Z k).protectedAt x s ∧
    (locked Z j x ∨ (¬upfront Z k x s ∧ ¬reserve Z k x s))

def primary (Z : D.Family) (j : J) (x : Mask A) (s : J → Bool) :=
  ¬(Z j).protectedAt x s ∧ (Allocation.main Z j x s ∨ strict Z j x s)

def primaryCount (Z : D.Family) (j : J) :=
  16384 * D.chargeMean j (fun x s => ind (primary Z j x s))

theorem strict_at (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (j : J) :
    D.Readable (D.ht j) (strict Z j) := by
  have top := top_le reg hh j
  refine Readable.exists' fun k => Readable.exists' fun i => Readable.exists' fun b =>
    Readable.static_and fun lt => ?_
  have vk := lt.trans top
  have test : D.Readable (D.ht j) (fun x s => D.PairEventAt x s j k i b) :=
    (readable_markZero (D:=D) (i:=j) le_rfl).comp₂ ((mark_at reg hh vk).comp₂
      (Readable.static_and fun eq => readable_positive (seen_from_higher reg hh eq lt.le) b) And) And
  exact test.comp₂ (((protected_at reg hh vk (Z k)).comp Not).comp₂
    ((locked_at reg hh Z top).comp₂
      (((upfront_at reg hh Z vk).comp Not).comp₂ ((reserve_at reg hh Z vk).comp Not) And) Or) And) And

theorem primary_early (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (j : J) :
    D.early j (fun x s => ind (primary Z j x s)) := by
  have a := (protected_at reg hh (top_le reg hh j) (Z j)).comp Not
  have b := (Allocation.main_at reg hh Z (j:=j) le_rfl).comp₂ (strict_at reg hh Z j) Or
  exact early_of_readable ((a.comp₂ b And).comp ind)

namespace Allocation
variable (u : Allocation Z) (a : Tickets D)

def residual (j : J) (r : J × J × Bool) : Draw J A := fun x s =>
  if (Z j).protectedAt x s ∨ primary Z j x s then 0 else u.tied j r x s

def sharedCount (j : J) (b C : Bool) :=
  ∑ r, 16384 * D.stageMean j b C false (u.residual j r)

theorem one_load (reg : D.Regular) (hh : D.Distinct)
    (q : D.SinglePair j) :
    u.due a j x s ≤ ind (primary Z j x s) + ∑ r, u.residual j r x s := by
  have mk : ¬unmarked D j :=
    fun h => unmarked_no reg hh h ⟨q.k,q.i,q.c,q.b,q.earlier,q.pair.trans (add_comm _ _)⟩
  by_cases paid : primary Z j x s
  · simpa [residual,paid,ind] using (u.due_limits a j x s).2
  by_cases off : (Z j).protectedAt x s
  · simp [due,mk,off,residual,paid,ind]
  have np : ¬main Z j x s := fun h => paid ⟨off,.inl h⟩
  have ns : ¬strict Z j x s := fun h => paid ⟨off,.inr h⟩
  have nf : ¬upfront Z j x s := fun h => np (.inl h)
  have nn := fun r (_ : r ∈ (univ : Finset (J × J × Bool))) => u.tied_nn j r x s
  simp only [due,mk,off,residual,paid,np,ind,ite_false,or_self,zero_add]
  apply max_le (sum_nonneg nn)
  apply Real.iSup_le _ (sum_nonneg nn)
  rintro ⟨k,i,b⟩
  by_cases le : level D k = level D j
  · have h := single_le_sum nn (mem_univ (k,i,b))
    simpa only [tied,le,nf,not_false_eq_true,and_self,ite_true] using h
  have eq0 : u.edgeCharge j (k,i,b) x s = 0 := by
    unfold edgeCharge
    split
    next ev =>
      rcases lt_or_gt_of_ne le with lt|gt
      · exact (ns ⟨k,i,b,lt,ev.1,ev.2.1,ev.2.2.imp And.right id⟩).elim
      exact u.later _ _ _ _ ev.1.2.2.1 gt _ _
    exact rfl
  rw [eq0]
  exact sum_nonneg nn

theorem one_budget (reg : D.Regular) (hh : D.Distinct)
    (q : D.SinglePair j) (b C : Bool) {p₀ t : ℝ}
    (price : primaryCount Z j ≤ p₀) (load : p₀ + u.sharedCount j b C ≤ 16384 * t) :
    D.stageMean j b C false (u.due a j) ≤ t := by
  let f : Draw J A := fun x s => ind (primary Z j x s)
  have h := D.stage_mono j b C false (g:=u.due a j)
    (h:=fun x s => f x s + ∑ r, u.residual j r x s) (fun _ _ => u.one_load a reg hh q)
  rw [D.stage_add j b C false f (fun x s => ∑ r, u.residual j r x s),
    stage_charge (primary_early reg hh Z j),stage_sum univ (u.residual j)] at h
  rw [sharedCount,← mul_sum] at load
  unfold primaryCount at price
  linarith only [price,h,load]

/-- All numbers are the counts before division by 16384, except for
the type-zero bound which uses scale 32. -/
structure Loads (P₀ : J → ℕ) : Prop where
  zero : ∀ j M, D.Top (D.ht M) (D.mark j) → ¬D.Represented (D.mark j) →
    ∀ b C, 8 * tripleRate D j + u.costs j b C ≤ 8
  primary : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    primaryCount Z j ≤ P₀ j
  shared : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    let t := sourceTarget q (P₀ j)
    ∀ b C, (P₀ j : ℝ) + u.sharedCount j b C ≤
      if C then 2555 + 2*debit q + t.α + 2*t.β - designation q
      else 1669 + t.α + 2*t.β + designation q

theorem load_budget (reg : D.Regular) (hh : D.Distinct) {P₀ : J → ℕ} (load : u.Loads P₀) :
    u.Budget a (tableNumbers Z reg hh P₀) where
  zero j mk no b C := by
    unfold unmarked at mk
    push Not at mk
    obtain ⟨M,e⟩ := mk
    have top : D.Top (D.ht M) (D.mark j) := by rw [e];exact D.height_top reg (hh.nz j)
    exact u.zero_budget a reg hh top b C (load.zero j M top no b C)
  one j q hz off b C := by
    apply u.one_budget a reg hh q b C (load.primary _ q hz off)
    rw [table_refill q reg hh P₀ hz]
    exact (load.shared j q hz off b C).trans_eq (by ring)
end Allocation
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.Allocation.load_budget
