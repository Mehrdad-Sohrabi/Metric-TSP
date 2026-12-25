import Reservations.QDoubleGrid
/-! # §13. Upper estimate for a double residual below the top of the upper mark
The calculation includes a fresh singleton, the common upper pivot and
the fresh upper slot in the double representation. No independence
between the two owner's residual events is required.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.QDouble
open Finset Classical Parity LocalBits UpperPanel LowerPanel SharedBits FixedShares PartnerCharge
set_option maxHeartbeats 4300000
set_option maxRecDepth 22000
set_option linter.unusedSectionVars false
variable {I J A R : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    (B : ResidualPair D (row p)) (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (eq : q.i = i) (e : D.mark j = D.mark k + D.value i b)
    (low : D.ht p.i < D.height (D.mark p.k))

def ids (i : J) := ![p.k,i,B.k,B.t,B.z]
def signs (b : Bool) := ![!p.c,b,B.d,B.e,B.f]
def orientation (i : J) (b : Bool) (s : J → Bool) : Coins :=
  fun t => decide (s (ids B i t) = signs B b t)

include reg hh adj eq e in
theorem order : D.ht B.k < D.ht i ∧ D.ht i < D.ht p.k := by
  have E := PortLaw.edge reg hh adj p q e
  have m := E.flip.owner hh eq
  rw [eq] at m
  constructor
  · exact D.lower_top (D.repr_top _ _ B.tk (m.symm.trans B.left)) (D.mark_lower i)
  · rw [←eq,E.same]
    exact q.earlier

include hh in
theorem injective (a : D.ht B.k < D.ht i) (c : D.ht i < D.ht p.k) :
    Function.Injective (ids B i) := by
  intro j k h
  have e := congrArg D.ht h
  have d := B.tk
  have f := B.zk
  have far : D.ht B.t ≠ D.ht B.z := fun e => B.distinct hh (D.inj e)
  fin_cases j <;> fin_cases k <;> simp [ids] at e ⊢ <;> omega

include reg hh adj hp hq eq e low
theorem detected (event : QSingle.excessEvent Z p k i b x s) :
    x (D.value p.k p.c) = 0 ∧ x (D.value i b) = 0 ∧ x (D.value B.k B.d) = x (D.value B.t B.e) ∧
    cell (observe (base B) x) (x (D.value p.i p.b)) (x (D.mark p.i)) (orientation B i b s) = 1 := by
  have E := PortLaw.edge reg hh adj p q e
  have opp := E.flip.p_ne hh eq
  have m := E.flip.owner hh eq
  rw [eq] at m
  have z : x (row p) = 0 := by rw [m];exact event.1.1.2.1.2.2.2.1
  have same : x (D.value B.k B.d) = x (D.value B.t B.e) := by
    have zz := z
    rw [B.left,map_add] at zz
    exact add_right_cancel (zz.trans (double_zero _).symm)
  obtain ⟨d,t,cov⟩ := CompleteIncidence.left_over reg hh adj hp hq eq opp event.1 event.2 low.ne'
  have pos := CompleteIncidence.positive reg hh adj hq eq opp p event.1.1 event.2
  have top := event.1.1.2.1.1
  rw [p.pair,map_add,t,zero_add] at top
  refine ⟨top,event.1.1.2.1.2.2.2.2.1,same,?_⟩
  unfold cell
  apply ite_eq_left
  refine ⟨t,d,decide_eq_true pos.2.2,decide_eq_true event.1.1.2.1.2.2.2.2.2,?_⟩
  have cv := prior_of_physical hh B m.symm z cov
  unfold prior at cv
  rw [same] at cv
  exact cv

theorem bound [Fintype R] [DecidableEq R] {r : R → A} (fr : D.Fresh r)
    (lo : ∀ l, D.Below (D.ht B.k) (r l))
    (z : (R → F) → Base) (u d : (R → F) → F)
    (he : ∀ x, z (observe r x) = observe (base B) x)
    (hu : ∀ x, u (observe r x) = x (D.value p.i p.b))
    (hd : ∀ x, d (observe r x) = x (D.mark p.i))
    (a : ℕ) (n : 32768 / (2:ℝ)^(Fintype.card R+8) = a) :
    ticks D (QSingle.excessEvent Z p k i b) ≤ ((a * ∑ w, ∑ s, cell (z w) (u w) (d w) s : ℕ) : ℝ) := by
  obtain ⟨mid,hi⟩ := order B reg hh adj eq e
  let v := fun w => z w 0
  let g := fun w s => (cell (z w) (u w) (d w) s : ℝ)
  have f := D.adjoin_fresh fr (D.top B.k B.d) (D.bound _) lo
  have f' := D.adjoin_fresh f (D.top i b) (D.bound _) (by
    rintro (_|l)
    · exact value_below_of_lt _ mid
    exact fun h hh => lo l h (mid.le.trans hh))
  have f'' := D.adjoin_fresh f' (D.top p.k p.c) (D.bound _) (by
    rintro (_|_|l)
    · exact value_below_of_lt _ hi
    · exact value_below_of_lt _ (mid.trans hi)
    exact fun h hh => lo l h ((mid.trans hi).le.trans hh))
  have h := D.oriented_table reg.complete f'' (ids B i) (injective B hh mid hi)
    (signs B b) (UpperPanel.extend (fun _ => 0) (liftCell v g))
  rw [←law v (fun w s => cell (z w) (u w) (d w) s) a n]
  erw [←h,ticks]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change ind (QSingle.excessEvent Z p k i b x s) ≤
    if x (D.value p.k p.c) = 0 then if x (D.value i b) = 0 then
      if x (D.value B.k B.d) = v (observe r x) then g (observe r x) (orientation B i b s)
      else 0 else 0 else 0
  by_cases ev : QSingle.excessEvent Z p k i b x s
  · obtain ⟨u,o,c,test⟩ := detected B reg hh adj hp hq eq e low ev
    have v' : x (D.value B.k B.d) = v (observe r x) := by unfold v;rw [he];exact c
    rw [ind_oneP ev,ite_eq_left u,ite_eq_left o,ite_eq_left v']
    unfold g
    rw [he,hu,hd,test,Nat.cast_one]
  rw [ind_zeroP ev]
  have nn : 0 ≤ g (observe r x) (orientation B i b s) := Nat.cast_nonneg _
  split_ifs <;> first | exact nn | exact le_rfl

end Reservations.Selection.System.Transfer.QDouble
#print axioms Reservations.Selection.System.Transfer.QDouble.bound
