import Reservations.DonorPhysical
import Reservations.DonorEmptyRow

/-!
# Complete-pair edges in §13

When the residual row is not represented, a linked mark can only
use a complete pair. In the zero upper-mark regime the real event
forces the positive upper test. Outside that regime the full
singleton costs at most 1024 counts, even without independence.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.EmptyRow
open Finset Parity LocalBits Classical FixedShares DonorTickets SharedBits
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {i j k : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)

include reg hh
theorem lower_sum (adj : Adj Z j k) (p : D.SinglePair j) (q : D.SinglePair k)
    (e : D.mark j = D.mark k + D.value i b) :
    row p = D.value q.i q.b + D.value i b := by
  obtain ⟨same,opp⟩ := upper_opposite reg hh adj p q
  rw [row_identity,e,same,opp,Bool.not_not,q.pair,add_right_comm,add_assoc (D.value q.i q.b),
    double_zero,add_zero]

theorem complete (adj : Adj Z j k) (q : D.SinglePair k)
    (no : ¬D.Represented (row p)) (e : D.mark j = D.mark k + D.value i b) :
    q.i = i ∧ q.b = !b ∧ row p = D.mark i := by
  have pair := lower_sum reg hh adj p q e
  have same : q.i = i := by
    by_contra h
    rw [pair] at no
    exact no (D.repr_pair (fun v => h (D.inj v)) q.b b)
  subst i
  have ne : q.b ≠ b := by
    intro eq
    rw [←eq,q.pair,add_right_comm,double_zero,zero_add] at e
    exact hh.sep _ _ _ e
  have opp : q.b = !b := by cases t : q.b <;> cases b <;> simp_all
  exact ⟨rfl,opp,by rw [pair,opp,add_comm,D.partner]⟩

theorem positive (adj : Adj Z j k) (hq : Z k = .single q)
    (no : ¬D.Represented (row p)) (hit : live Z j k i b x s)
    (act : x (D.mark p.k) = 0) : D.PositiveC x s p.k (!p.c) := by
  obtain ⟨eq,opp,_⟩ := complete reg hh adj q no hit.2.1.2.2.1
  obtain ⟨same,upperOpp⟩ := upper_opposite reg hh adj p q
  obtain ⟨mark,bit,sign⟩ := hit.2.1.2.2.2
  have low : D.symbol x s q.i q.b = 5 := by
    rw [symbol_five,eq,opp,← D.mark_partner,map_add,mark,bit,sign]
    cases b <;> simp
  have actual : x (D.value q.k q.c) = 0 := by
    have z := hit.2.1.2.1
    rw [q.pair,map_add,(symbol_five.mp low).2.1,zero_add] at z
    exact z
  rw [same] at act
  rw [same,upperOpp,Bool.not_not]
  refine ⟨act,actual,?_⟩
  by_contra neg
  have top : D.symbol x s q.k q.c = 5 := symbol_five.mpr ⟨act,actual,neg⟩
  have key := (key55_iff q x s).mpr ⟨low,top⟩
  apply hit.2.2.2
  left
  have code := adj.facts.1.2
  rw [hq] at code ⊢
  exact protected_of_identical _ (.inl code) (by rw [key];decide)

theorem inactive_limit (adj : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (m : J) :
    ticks D (fun x s => live Z j k i b x s ∧ x (D.mark m) ≠ 0) ≤ 1024 := by
  have lo := (shared_below reg hh e adj.facts.2.1.symm).trans (top_le reg hh j)
  let v : Fin 4 → A := ![D.mark j,D.value i b,D.mark i,D.mark m]
  have bound : ∀ r, D.Below D.n (v r) := by
    intro r
    fin_cases r
    · exact D.mark_below _
    · exact D.value_below _ _
    · exact D.mark_below _
    exact D.mark_below _
  let g : Draw J A := fun x _ => ∏ r, miss (v r) x
  let f : Draw J A := fun x s => ind (s i = b) * g x s
  let t : Draw J A := fun x s => ind (live Z j k i b x s ∧ x (D.mark m) ≠ 0)
  have cap : 1/32 ≤ D.mean f := by
    have h := intersection D reg univ v bound
    norm_num at h
    unfold f
    rw [coin_half D i b (f:=g) (fun _ _ => rfl)]
    unfold g
    rw [D.mean_ignore]
    linarith only [h]
  have le : D.mean t + D.mean f ≤
      D.mean (fun x s => miss (D.mark j) x * D.singleCharge i b x s) := by
    rw [← D.mean_add]
    apply D.mean_mono
    intro x s
    have hf : f x s = (miss (D.mark j) x * D.singleCharge i b x s) * miss (D.mark m) x := by
      simp only [f,g,Fin.prod_univ_succ,v,Finset.univ_eq_empty,prod_empty,Matrix.cons_val_zero,
        Matrix.cons_val_succ,singleCharge]
      ring
    rw [hf]
    by_cases a : live Z j k i b x s ∧ x (D.mark m) ≠ 0
    · simp [t,a,miss,a.1.2.1.1,a.2,charge_unit a.1.2.1.2.2.2,ind]
    rw [show t x s = 0 from ind_zeroP a,zero_add]
    exact mul_le_of_le_one_right (mul_nonneg (miss_bounds _ _).1
      (by unfold singleCharge; exact mul_nonneg (mul_nonneg (miss_bounds _ _).1
        (miss_bounds _ _).1) (ind_nonneg _))) (miss_bounds _ _).2
  have mean := D.single_mean hh reg lo b
  unfold chargeMean at mean
  change 32768 * D.mean t ≤ 1024
  linarith only [le,cap,mean]

end Reservations.Selection.System.Transfer.EmptyRow
#print axioms Reservations.Selection.System.Transfer.EmptyRow.inactive_limit
#print axioms Reservations.Selection.System.Transfer.EmptyRow.positive
