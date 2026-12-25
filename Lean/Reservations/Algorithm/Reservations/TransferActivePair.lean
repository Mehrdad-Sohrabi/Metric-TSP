import Reservations.TransferPartnerSource

/-!
# Full mutual payment when the common top has mark bit one

Only the covered key 61 can occur at a type-one endpoint with
this top bit. Both of its negative entries are full. Layout 200
is excluded by the incident edge itself, and a double endpoint
cannot be covered in this state.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {w : OwnerPlan Z} {i j k M N : J} {b d : Bool}
    {x : Mask A} {s : J → Bool}

theorem no_double_cover (P : D.Doubled k) (hi : x (D.mark P.i) ≠ 0) :
    ¬(Profile.double P).protectedAt x s := by
  have outer : D.symbol x s P.i P.d ≤ 2 := by
    rw [symbol,digit,ite_eq_left ((binary _).resolve_left hi)]
    split <;> decide
  have digit6 (t : J) (c : Bool) : D.symbol x s t c ≤ 6 := (digit_range _ _ _).2
  have small : ((Profile.double P).item x s).key / 1000 ≤ 2 := by
    rw [P.labels]
    have a := digit6 P.k P.b
    have u := digit6 P.i (!P.d)
    have v := digit6 P.l P.c
    omega
  have code := code_double P
  unfold Profile.protectedAt protectedPair doubleCovered
  rintro (⟨h,_⟩|⟨_,h⟩)
  · omega
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact (not_lt.mpr small) h.1.1.1

theorem only_key (p : D.SinglePair k) (hpc : ¬D.pairedChild k)
    (act : x (D.mark k) = 0) (hi : x (D.mark p.k) ≠ 0)
    (pay : (Profile.single p).protectedAt x s) :
    10 * D.symbol x s p.i p.b + D.symbol x s p.k p.c = 61 := by
  have eq : x (D.value p.i p.b) = x (D.value p.k p.c) := by
    rw [p.pair,map_add] at act
    exact add_right_cancel (act.trans (double_zero _).symm)
  have c := (binary _).resolve_left hi
  unfold Profile.protectedAt at pay
  rw [code_single p hpc,single_key] at pay
  have force : ∀ (v z : F) (l h : Bool), protectedPair 100
      (10 * digit v z l + digit v 1 h) → 10 * digit v z l + digit v 1 h = 61 := by
    unfold protectedPair
    decide +kernel
  unfold symbol at pay ⊢
  rw [eq,c] at pay ⊢
  exact force _ _ _ _ pay

theorem covered_at_top (hw : NeedsReadable w) (ex : TopExclusion D)
    (lt : D.ht k < D.ht j) (act : x (D.mark k) = 0) (neg : s k ≠ b)
    (top : D.Top (D.ht N) (D.mark k)) (hi : x (D.mark N) ≠ 0)
    (e : D.mark k = D.mark i + D.value M d) (tie : level D i = level D k)
    (h : (Z k).protectedAt x s) : 1 ≤ w.src j k b x s := by
  apply le_trans _ (table_src hw lt act neg)
  cases hp : Z k with
  | empty n =>
    rw [hp] at h
    exact (zero_not_protected (Z:=Z) (j:=k) (by rw [hp];rfl) (hp.symm ▸ h)).elim
  | double p =>
    have hk := D.inj (D.unique_top (D.repr_top _ _ p.lt p.left) top)
    rw [hp] at h
    exact (no_double_cover p (by rw [hk];exact hi) h).elim
  | single p =>
    have hpc := ex _ p _ _ _ e tie.le
    have hk := D.inj (D.unique_top (D.repr_top _ _ p.earlier
      (p.pair.trans (add_comm _ _))) top)
    rw [hp] at h
    have key := only_key p hpc act (by rw [hk];exact hi) h
    have code : (Profile.single p).code = .l100 := by simp [Profile.code,hpc]
    simp only [Profile.read,singlePanel,act,key,code]
    exact probe_full61 _ _

def PairFunding (w : OwnerPlan Z) : Prop :=
  ∀ i k M d x s, D.PairEventAt x s i k M d →
    ¬(Z i).protectedAt x s → ¬(Z k).protectedAt x s →
      1 ≤ w.request i x s + w.request k x s

theorem Allocation.pair_funding {u : Allocation Z} {a : Tickets D} {P : J → Totals}
    (reg : D.Regular) (hh : D.Distinct) (pay : u.Budget a P) :
    PairFunding (u.plan a reg hh pay) := by
  intro i k M d x s ev oi ok
  rw [plan_request reg hh pay,plan_request reg hh pay]
  exact u.pair_cost a reg hh ev oi ok

theorem tied_payment (reg : D.Regular) (hh : D.Distinct)
    (hw : NeedsReadable w) (ex : TopExclusion D) (funds : PairFunding w)
    (q : D.SinglePair j) (ni : s q.i ≠ q.b) (nk : s q.k ≠ q.c)
    (tk : D.Top (D.ht N) (D.mark q.k)) (ti : D.Top (D.ht N) (D.mark q.i))
    (hi : x (D.mark N) ≠ 0) (ev : D.PairEventAt x s q.k q.i M d) :
    1 ≤ w.src j q.k q.c x s + w.src j q.i q.b x s := by
  have tie : level D q.k = level D q.i :=
    (D.unique_top (D.height_top reg (hh.nz _)) tk).trans (D.unique_top ti (D.height_top reg (hh.nz _)))
  by_cases pk : (Z q.k).protectedAt x s
  · exact (covered_at_top hw ex q.below ev.1 nk tk hi ev.2.2.1 tie.symm pk).trans
      (le_add_of_nonneg_right (w.src_range _ _ _ _ _).1)
  by_cases pi : (Z q.i).protectedAt x s
  · exact (covered_at_top hw ex (q.earlier.trans q.below) ev.2.1 ni ti hi
      (cancel_right ev.2.2.1).symm tie pi).trans (le_add_of_nonneg_left (w.src_range _ _ _ _ _).1)
  exact (funds _ _ _ _ _ _ ev pk pi).trans (add_le_add
    (request_src reg hh hw q.below ev.1 nk)
    (request_src reg hh hw (q.earlier.trans q.below) ev.2.1 ni))

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.tied_payment
