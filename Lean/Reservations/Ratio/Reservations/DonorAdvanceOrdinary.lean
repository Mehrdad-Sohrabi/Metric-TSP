import Reservations.DonorAdvanceRebate
import Reservations.ZeroNextRBalance

/-! # §13. Ordinary edge corrections after the single endpoint's rebate

Every active triple left on a mixed edge either occurs on the double
row itself or has a specific partner relation. The latter requires
two low endpoints, a paired double residual, a positive upper sign
at the single endpoint and an inactive lower mark there.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighRebate
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  LowerOne SharedBits PartnerCharge
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)

def exposed (p : D.SinglePair j) (q : D.SinglePair k) (i : J) (b : Bool) : SharedBits.Event J A :=
  fun x s => Isolated.activeTriple p q.i i q.b b x s ∧
    (twice D (row p) ∨
      (¬twice D (row p) ∧ low p ∧ lowPair q ∧ twice D (row q) ∧
       D.mark i = D.value p.i p.b + D.value q.i (!q.b) ∧
       s p.k = p.c ∧ x (D.mark p.i) ≠ 0 ∧ x (D.value p.i p.b) ≠ 0))

def unpaid (Z : D.Family) (p : D.SinglePair j) (q : D.SinglePair k) (i : J) (b : Bool) :
    SharedBits.Event J A := fun x s =>
  remainder Z (omitted Z) j k i b x s ∧ (exposed p q i b x s ∨ exposed q p i b x s)

variable (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b) (o : Ordinary p q i)
    (hit : remainder Z (omitted Z) j k i b x s)
    (tri : Isolated.activeTriple p q.i i q.b b x s)

include hh hp e o hit tri in
theorem relation (one : ¬twice D (row p)) (pos : s p.k = p.c)
    (nz : x (D.mark p.i) ≠ 0) (B : RowPair D (row p)) (r : LowerOne.Form)
    (fit : r.fits B) (block : r.block = true) :
    D.mark i = D.value p.i p.b + D.value q.i (!q.b) := by
  have rel := RSingle.aligned hh e o one B
  have u := tri.2.1
  have v := tri.2.2.1
  have w := hit.1.2.1.2.2.2.2.1
  have off := (RSingle.open_lower hp hit.1 tri pos).2 nz
  cases r <;> try contradiction
  · have g : D.mark B.u = D.mark p.i + D.mark B.t := by
      simpa [Form.fits,Form.bits,OneLow.basis,combination,pairRows,Fin.sum_univ_succ] using fit
    have h := congrArg x g
    rw [map_add] at h
    unfold RSingle.Aligned at rel
    split at rel <;> obtain ⟨bu,ba,bt,bb⟩ := rel <;> rw [bu,bt,u,v,add_zero] at h <;>
      exact (nz h.symm).elim
  have g : D.mark B.u = D.value p.i p.b + (D.value B.t B.b + D.mark B.t) := by
    simpa [Form.fits,Form.bits,OneLow.basis,combination,pairRows,Fin.sum_univ_succ] using fit
  unfold RSingle.Aligned at rel
  split at rel <;> obtain ⟨bu,ba,bt,bb⟩ := rel <;> rw [bu,bt,bb] at g
  · rwa [D.mark_partner] at g
  have h := congrArg x g
  rw [map_add,map_add,u,v,w,zero_add,add_zero] at h
  exact (off h.symm).elim

include reg hh hp hq e o
theorem locate (rp : D.Represented (row p)) (ds : twice D (row p) ∨ twice D (row q))
    (hit : remainder Z (omitted Z) j k i b x s)
    (tri : Isolated.activeTriple p q.i i q.b b x s) :
    exposed p q i b x s ∨ exposed q p i b x s := by
  by_cases tw : twice D (row p)
  · exact .inl ⟨tri,.inl tw⟩
  have double := ds.resolve_left tw
  have yes := RSingle.eligible reg hh e o tw rp
  have off : ¬RSingle.extra p x s :=
    fun a => hit.2.1 (.inl ⟨p,q,i,b,hp,hq,yes,o,hit.1,tri,a⟩)
  have pos : s p.k = p.c := by_contra fun z => off (.inl z)
  by_cases active : x (D.mark p.i) = 0
  · have neg := (RSingle.open_lower hp hit.1 tri pos).1 active
    have upper : s q.k = !q.c := by rw [←e.same,←e.opposite,pos]
    refine .inr ⟨⟨by rw [←e.same];exact tri.1,active,tri.2.2.1,?_⟩,.inl double⟩
    rw [evenSigns,decide_eq_true upper,decide_eq_false neg,decide_eq_true hit.1.2.1.2.2.2.2.2]
    decide
  have lo := yes.2.2.2.resolve_right fun hi => off (.inr ⟨active,.inl hi⟩)
  have rel : D.mark i = D.value p.i p.b + D.value q.i (!q.b) := by
    by_contra ne
    exact off (.inr ⟨active,.inr fun B r fit g => ne (relation hh hp e o hit tri tw pos active B r fit g)⟩)
  have pair : paired q := by
    refine ⟨i,!b,?_⟩
    have eq := e.right
    rw [row] at eq
    rw [←cancel_right eq.symm,←D.mark_partner i b,rel,←D.mark_partner q.i q.b]
    ac_rfl
  exact .inl ⟨tri,.inr ⟨tw,lo,⟨DoubleSheet.low_pair reg hh pair double,pair⟩,double,
    rel,pos,active,(RSingle.open_lower hp hit.1 tri pos).2 active⟩⟩

theorem recovered (rp : D.Represented (row p)) (rq : D.Represented (row q))
    (ds : twice D (row p) ∨ twice D (row q)) :
    ticks D (RDouble.revived Z p q i b) ≤ ticks D (unpaid Z p q i b) +
      (ticket D (omitted Z) j k + ticket D (omitted Z) k j) := by
  unfold ticket ticks
  rw [←mul_add,←mul_add,←D.mean_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  by_cases rev : RDouble.revived Z p q i b x s
  swap
  · rw [ind_zeroP rev]
    exact add_nonneg (ind_nonneg _) (add_nonneg (ind_nonneg _) (ind_nonneg _))
  rw [ind_oneP rev]
  by_cases l : omitted Z j k x s
  · rw [ind_oneP l]
    exact le_add_of_nonneg_of_le (ind_nonneg _) (le_add_of_nonneg_right (ind_nonneg _))
  by_cases r : omitted Z k j x s
  · rw [ind_oneP r]
    exact le_add_of_nonneg_of_le (ind_nonneg _) (le_add_of_nonneg_left (ind_nonneg _))
  have rem : remainder Z (omitted Z) j k i b x s := ⟨rev.1,l,r⟩
  have u : unpaid Z p q i b x s := by
    refine ⟨rem,?_⟩
    rcases rev.2 with t|t
    · exact locate reg hh hp hq e o rp ds rem t
    exact (locate reg hh hq hp e.flip o.flip rq ds.symm rem.flip t).symm
  rw [ind_oneP u]
  exact le_add_of_nonneg_right (add_nonneg (ind_nonneg _) (ind_nonneg _))

def Balance (Z : D.Family) (M : J → Menu (A:=A))
    (p : D.SinglePair j) (q : D.SinglePair k) (i : J) (b : Bool) : Prop :=
  ∀ (B : RowPair D (row p)) (up : Bool) (r : HighExact.Form),
    RSingle.Aligned B q i b up → RDouble.fits B r →
    ticks D (unpaid Z p q i b) + RDouble.tariff r up ≤
      ticks D (RDouble.removed Z B up k i b) +
      min (quote M j k (D.value i b) : ℝ) (quote M k j (D.value i b) : ℝ)

theorem balance {M : J → Menu (A:=A)}
    (rp : D.Represented (row p)) (rq : D.Represented (row q))
    (ds : twice D (row p) ∨ twice D (row q)) (h : Balance Z M p q i b) :
    RDouble.Balance Z (ticket D (omitted Z)) M p q i b := by
  intro B up r a fit
  linarith only [h B up r a fit,recovered reg hh hp hq e o rp rq ds]

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighRebate
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighRebate.balance
