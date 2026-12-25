import Reservations.QDoubleOnly

/-! # §13. A single representation pays its own ordinary triple

Disjointness only uses uniqueness at the paying endpoint. The other
endpoint can therefore have a double residual without losing this rebate.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighRebate
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  LowerOne SharedBits PartnerCharge RSingle
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)

def triple (Z : D.Family) : Omitted J A := fun j k x s =>
  ∃ (p : D.SinglePair j) (q : D.SinglePair k) (i : J) (b : Bool),
    Z j = .single p ∧ Z k = .single q ∧ Eligible p ∧ Ordinary p q i ∧
    live Z j k i b x s ∧ Isolated.activeTriple p q.i i q.b b x s ∧ RSingle.extra p x s

theorem extend (z : taken Z j k x s) : triple Z j k x s := by
  obtain ⟨p,q,i,b,hp,hq,yes,_,r⟩ := z
  exact ⟨p,q,i,b,hp,hq,yes,r⟩

include reg hh
theorem one_triple (a : Adj Z j k) (g : Adj Z j l) (ne : k ≠ l)
    (take : triple Z j k x s) (other : triple Z j l x s) : False := by
  obtain ⟨p,q,i,b,hp,hq,yes,o,ev,tri,ex⟩ := take
  obtain ⟨p',w,u,d,hp',_,_,v,ev',_⟩ := other
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  have E := edge reg hh a p q ev.2.1.2.2.1
  have G := edge reg hh g p w ev'.2.1.2.2.1
  obtain ⟨a',b',c,f,lt,eq⟩ := id yes.1
  have z := RSingle.joint hh E G o v yes.2.1 ⟨a',b',c,f,lt,eq⟩ ne
  obtain ⟨rfl,rfl⟩ := value_inj hh z
  have pos := RSingle.positive tri ev.2.1.2.2.2.2.2 ev'.2.1.2.2.2.2.2
  have off := (ex.resolve_left (not_not.mpr pos)).1
  have up := tri.1
  have lower : x (D.value p.i p.b) = 0 := by
    have h := congrArg x E.left
    rw [row,map_add,map_add,up,ev.2.1.2.2.2.2.1,ev'.2.1.2.2.2.2.1,add_zero,zero_add] at h
    exact h
  have top := ev.2.1.1
  rw [p.pair,map_add,lower,zero_add] at top
  apply ev.2.2.1
  left
  rw [hp]
  exact owner_paid p x s top lower up (by simp [ownCover,pos,off])

theorem triple_invoice (a : Adj Z j k) (hp : Z j = .single p) (take : triple Z j k x s) :
    x (D.mark j) = 0 ∧ RSingle.invoice Z p x s ∧ ¬primary Z j x s := by
  obtain ⟨p',q,i,b,hp',_,_,o,ev,tri,ex⟩ := take
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  have e := edge reg hh a p q ev.2.1.2.2.1
  refine ⟨ev.2.1.1,.inr ⟨⟨fun z => ev.2.2.1 (.inl z),.inr ?_⟩,ex⟩,
    fun h => ev.2.2.1 (.inr (.inr ⟨a.facts.1.1,h⟩))⟩
  rcases lt_or_gt_of_ne (show D.ht i ≠ D.ht q.i from fun h => o.right (D.inj h.symm)) with l|l
  · exact ⟨⟨q.i,i,q.b,b,l,e.left⟩,tri⟩
  refine ⟨⟨i,q.i,b,q.b,l,e.left.trans (add_comm _ _)⟩,tri.1,tri.2.2.1,tri.2.1,?_⟩
  have z := tri.2.2.2
  unfold evenSigns at z ⊢
  rw [add_right_comm]
  exact z

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighRebate
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighRebate.one_triple
