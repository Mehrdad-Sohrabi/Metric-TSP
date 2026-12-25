import Reservations.ZeroNextRInvoice
/-! # §13. A skipped ordinary triple can be charged only once -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  LowerOne SharedBits PartnerCharge
set_option maxHeartbeats 5200000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {M : J → Menu (A:=A)}
    {p : D.SinglePair j} {q : D.SinglePair k} {B : RowPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b)

variable {l : J} {w : D.SinglePair l} {u : J} {d : Bool}

theorem joint (hh : D.Distinct) (e : Edge p q i b) (f : Edge p w u d)
    (o : Ordinary p q i) (v : Ordinary p w u)
    (one : ¬twice D (row p)) (B : RowPair D (row p))
    (ne : k ≠ l) : D.value q.i q.b = D.value u d := by
  have diff : D.value i b ≠ D.value u d := by
    rw [←e.label,←f.label]
    exact nonsingleton hh ne
  have a := aligned hh e o one B
  have g := aligned hh f v one B
  unfold Aligned at a g
  split at a <;> obtain ⟨h,j',k',m⟩ := a <;>
    split at g <;> obtain ⟨r,t,y,z⟩ := g
  · exact (diff (by rw [←h,←j',r,t])).elim
  · rw [←k',←m,y,z]
  · rw [←h,←j',r,t]
  exact (diff (by rw [←k',←m,y,z])).elim

theorem positive (tri : Isolated.activeTriple p q.i i q.b b x s)
    (a : s i = b) (c : s q.i = q.b) : s p.k = p.c := by
  have par := tri.2.2.2
  rw [evenSigns,flip_flag,decide_eq_true a,decide_eq_true c] at par
  by_contra h
  rw [decide_eq_false h] at par
  exact (by decide : ¬Even (pop (!false) + pop true + pop true)) par

include reg hh
theorem distinct (a : Adj Z j k) (g : Adj Z j l) (ne : k ≠ l)
    (take : taken Z j k x s) (other : taken Z j l x s) : False := by
  obtain ⟨p,q,i,b,hp,hq,yes,_,o,ev,tri,ex⟩ := take
  obtain ⟨p',w,u,d,hp',_,_,_,v,ev',_⟩ := other
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  have E := edge reg hh a p q ev.2.1.2.2.1
  have G := edge reg hh g p w ev'.2.1.2.2.1
  obtain ⟨a',b',c,f,lt,eq⟩ := id yes.1
  have z := joint hh E G o v yes.2.1 ⟨a',b',c,f,lt,eq⟩ ne
  obtain ⟨rfl,rfl⟩ := value_inj hh z
  have pos := positive tri ev.2.1.2.2.2.2.2 ev'.2.1.2.2.2.2.2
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

theorem restore (a : Adj Z j k) (hp : Z j = .single p) (take : taken Z j k x s) :
    x (D.mark j) = 0 ∧ invoice Z p x s ∧ ¬primary Z j x s := by
  obtain ⟨p',q,i,b,hp',_,yes,_,o,ev,tri,ex⟩ := take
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

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.distinct
