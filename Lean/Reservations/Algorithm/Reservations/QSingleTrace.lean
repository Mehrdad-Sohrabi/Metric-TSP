import Reservations.QSingleGrid

/-! # §13. Three fresh pivots for a nonpaired lower Q incidence
The mark of the singleton owner is the residual. Its own pivot is
above the two-slot representation, and below the common upper slot.
Thus the singleton slot, the common upper slot and the upper residual
slot all have their actual required conditional probabilities.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.QSingle
open Finset Classical Parity LocalBits OneHigh SharedBits FixedShares PartnerCharge
set_option maxHeartbeats 4300000
set_option maxRecDepth 22000
set_option linter.unusedSectionVars false
variable {I J A R : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    (B : RowPair D (row p)) (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (eq : q.i = i) (e : D.mark j = D.mark k + D.value i b)
    (low : D.ht p.i < D.height (D.mark p.k)) (once : ¬twice D (row p))

def ids (i : J) := ![p.k,i,B.u,B.t]
def signs (b : Bool) := ![!p.c,b,B.a,B.b]
def orientation (i : J) (b : Bool) (s : J → Bool) : Signs :=
  fun t => decide (s (ids B i t) = signs B b t)

def excessEvent (Z : D.Family) (p : D.SinglePair j) (k i : J) (b : Bool) : SharedBits.Event J A :=
  fun x s => remainder Z (omitAt Z) j k i b x s ∧ x (D.mark p.k) = 0

include reg hh adj eq e in
theorem order : D.ht B.u < D.ht i ∧ D.ht i < D.ht p.k := by
  have E := PortLaw.edge reg hh adj p q e
  have m := E.flip.owner hh eq
  rw [eq] at m
  constructor
  · exact D.lower_top (D.repr_top _ _ B.lt (m.symm.trans B.eq)) (D.mark_lower i)
  · rw [←eq,E.same]
    exact q.earlier

theorem injective (a : D.ht B.u < D.ht i) (c : D.ht i < D.ht p.k) :
    Function.Injective (ids B i) := by
  intro j k h
  have e := congrArg D.ht h
  have d := B.lt
  fin_cases j <;> fin_cases k <;> simp [ids] at e ⊢ <;> omega

include reg hh adj hp hq eq e low once
theorem detected (event : excessEvent Z p k i b x s) :
    x (D.value p.k p.c) = 0 ∧ x (D.value i b) = 0 ∧ x (D.value B.u B.a) = x (D.value B.t B.b) ∧
    liveCell (observe (OneLow.basis B) x) (x (D.mark B.u)) (orientation B i b s) = 1 := by
  have E := PortLaw.edge reg hh adj p q e
  have opp := E.flip.p_ne hh eq
  have m := E.flip.owner hh eq
  rw [eq] at m
  have z : x (row p) = 0 := by rw [m];exact event.1.1.2.1.2.2.2.1
  have same : x (D.value B.u B.a) = x (D.value B.t B.b) := by
    have zz := z
    rw [B.eq,map_add] at zz
    exact add_right_cancel (zz.trans (double_zero _).symm)
  obtain ⟨d,t,cov⟩ := CompleteIncidence.left_over reg hh adj hp hq eq opp event.1 event.2 low.ne'
  have pos := CompleteIncidence.positive reg hh adj hq eq opp p event.1.1 event.2
  have top := event.1.1.2.1.1
  rw [p.pair,map_add,t,zero_add] at top
  refine ⟨top,event.1.1.2.1.2.2.2.2.1,same,?_⟩
  unfold liveCell
  apply ite_eq_left
  refine ⟨t,d,decide_eq_true pos.2.2,decide_eq_true event.1.1.2.1.2.2.2.2.2,?_⟩
  have cv := CompleteIncidence.seen B once m z hh cov
  rw [same] at cv
  exact cv

theorem bound [Fintype R] [DecidableEq R] {r : R → A} (fr : D.Fresh r)
    (lo : ∀ l, D.Below (D.ht B.u) (r l))
    (z : (R → F) → Bits) (d : (R → F) → F)
    (he : ∀ x, z (observe r x) = observe (OneLow.basis B) x)
    (hd : ∀ x, d (observe r x) = x (D.mark B.u))
    (a : ℕ) (n : 32768 / (2:ℝ)^(Fintype.card R+7) = a) :
    ticks D (excessEvent Z p k i b) ≤ ((a * ∑ w, ∑ s, liveCell (z w) (d w) s : ℕ) : ℝ) := by
  obtain ⟨mid,hi⟩ := order B reg hh adj eq e
  let v := fun w => z w 2
  let g := fun w s => (liveCell (z w) (d w) s : ℝ)
  have f := D.adjoin_fresh fr (D.top B.u B.a) (D.bound _) lo
  have f' := D.adjoin_fresh f (D.top i b) (D.bound _) (by
    rintro (_|l)
    · exact value_below_of_lt _ mid
    exact fun h hh => lo l h (mid.le.trans hh))
  have f'' := D.adjoin_fresh f' (D.top p.k p.c) (D.bound _) (by
    rintro (_|_|l)
    · exact value_below_of_lt _ hi
    · exact value_below_of_lt _ (mid.trans hi)
    exact fun h hh => lo l h ((mid.trans hi).le.trans hh))
  have h := D.oriented_table reg.complete f'' (ids B i) (injective B mid hi)
    (signs B b) (foldRows (fun _ => 0) (liftCell v g))
  rw [←law v (fun w s => liveCell (z w) (d w) s) a n]
  erw [←h,ticks]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change ind (excessEvent Z p k i b x s) ≤
    if x (D.value p.k p.c) = 0 then if x (D.value i b) = 0 then
      if x (D.value B.u B.a) = v (observe r x) then g (observe r x) (orientation B i b s)
      else 0 else 0 else 0
  by_cases ev : excessEvent Z p k i b x s
  · obtain ⟨u,o,c,test⟩ := detected B reg hh adj hp hq eq e low once ev
    have v' : x (D.value B.u B.a) = v (observe r x) := by unfold v;rw [he];exact c
    rw [ind_oneP ev,ite_eq_left u,ite_eq_left o,ite_eq_left v']
    unfold g
    rw [he,hd,test,Nat.cast_one]
  rw [ind_zeroP ev]
  have nn : 0 ≤ g (observe r x) (orientation B i b s) := Nat.cast_nonneg _
  split_ifs <;> first | exact nn | exact le_rfl

end Reservations.Selection.System.Transfer.QSingle
#print axioms Reservations.Selection.System.Transfer.QSingle.bound
