import Reservations.DonorAdvancePreferred
import Reservations.DonorAdvanceForms
import Reservations.ZeroNextRDoubleForms

/-! # §13. Uniqueness of the distinguished upper slot

The 0101 dependence puts the owner's lower index above both lower
indices of the two representations. The 1111 dependence puts it below
the first one. Thus the two cannot coexist. Two dependences of the
same type determine identical first indices. Consequently an arbitrary
choice of witness pays every incidence that requires the dependent price.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {r t : Witness.Form}
    {B C : ResidualPair D (row p)}
    (reg : D.Regular) (hh : D.Distinct)

theorem form_0101 : LowerPanel.Related B .d0101 ↔ D.mark B.k = D.mark p.i + D.mark B.t := by
  change D.mark p.i = D.value B.t B.e + D.mark B.t + D.value B.z B.f ↔ _
  rw [add_right_comm,B.owner]
  exact ⟨fun h => (cancel_right h).symm,fun h => (cancel_right h).symm⟩

theorem form_1111 : LowerPanel.Related B .d1111 ↔
    D.mark B.k = D.value p.i (!p.b) + D.value B.t (!B.e) := by
  change D.value p.i (!p.b) = D.mark B.t + D.value B.z B.f ↔ _
  have h : D.mark B.t + D.value B.z B.f = D.mark B.k + D.value B.t (!B.e) := by
    rw [B.owner,←D.mark_partner,add_add_add_comm,double_zero,zero_add,add_comm]
  rw [h]
  exact ⟨fun u => (cancel_right u).symm,fun u => (cancel_right u).symm⟩

include hh
theorem disjoint (h : LowerPanel.Related B .d0101) (v : LowerPanel.Related C .d1111)
    (lt : D.ht p.i < D.ht C.k) (no : ¬paired p) : False := by
  change D.mark p.i = D.value B.t B.e + D.mark B.t + D.value B.z B.f at h
  change D.value p.i (!p.b) = D.mark C.t + D.value C.z C.f at v
  rw [D.mark_partner] at h
  obtain ⟨a,b⟩ := LowerPanel.both_below (B.distinct hh) h
  have u := (LowerPanel.both_below (LowerPanel.sndLow C lt no |>.distinct hh).symm
    (cancel_right v).symm).1
  rcases B.cases_pair hh C.first with y|y
  · have g : C.t = B.t := congrArg RowPair.t y
    rw [g] at u
    exact a.asymm u
  have g : C.t = B.z := congrArg RowPair.t y
  rw [g] at u
  exact b.asymm u

include reg
theorem canonical (good : Boost p) (a : LowerPanel.Related B r) (v : LowerPanel.Related C t) :
    B.k = C.k ∧ B.d = C.d := by
  have top := D.inj (D.unique_top B.top C.top)
  have same : B.t = C.t := by
    cases r <;> cases t
    · have u := form_0101.mp a
      rw [top] at u
      exact hh.inj (add_left_cancel (u.symm.trans (form_0101.mp v)))
    · exact (disjoint hh a v (DoubleSheet.low_side reg hh C good.1) good.2.2).elim
    · exact (disjoint hh v a (DoubleSheet.low_side reg hh B good.1) good.2.2).elim
    have u := form_1111.mp a
    rw [top] at u
    exact (value_inj hh (add_left_cancel (u.symm.trans (form_1111.mp v)))).1
  rcases C.cases_pair hh B.first with y|y
  · exact ⟨top,congrArg RowPair.a y⟩
  exact (C.distinct hh (same.symm.trans (congrArg RowPair.t y))).elim

theorem required (hp : Z j = .single p) (e : Edge p q i b) (good : Boost p)
    (atB : FirstAt B q i b) (rel : LowerPanel.Related B r) : preferred Z j k := by
  have h : active Z j := ⟨⟨p,hp,good,B,r,rel⟩⟩
  refine ⟨h,?_⟩
  unfold chosen
  rw [e.label]
  obtain ⟨p',hp',_,C,t,v⟩ := witness h
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  obtain ⟨u,d⟩ := canonical reg hh good rel v
  change D.value i b = D.value C.k C.d
  rw [←u,←d,atB.up,atB.sign]

open RDouble
def simple (p : D.SinglePair j) (q : D.SinglePair k) (i : J) : Prop :=
  paired p ∨ D.Fresh (adjoin (D.mark i) (D.pairRows p.i q.i p.b q.b))

theorem ordinary_cases [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (hp : Z j = .single p) (e : Edge p q i b) (o : Ordinary p q i)
    (lo : low p) (lq : low q) (tw : twice D (row p))
    (off : ¬preferred Z j k) : simple p q i := by
  by_cases pair : paired p
  · exact .inl pair
  right
  have lc := of_decide_eq_true (RSingle.up_low reg hh e o lo lq)
  have la := of_decide_eq_true (RSingle.up_low reg hh e.flip o.flip lq lo)
  let U : RowPair D (row p) := ⟨i,q.i,b,q.b,lc,e.left.trans (add_comm _ _)⟩
  have aux : ∃ B : ResidualPair D (row p), FirstAt B q i b := by
    obtain ⟨m,h⟩ := tw
    obtain ⟨z,d,lt,eq⟩ := h (!b)
    have same := D.inj (D.unique_top (D.repr_top _ _ lt eq) (D.repr_top _ _ U.lt U.eq))
    change m = i at same
    subst m
    exact ⟨⟨i,q.i,z,b,q.b,d,lc,lt,U.eq,eq⟩,⟨rfl,rfl,rfl,rfl⟩⟩
  obtain ⟨B,atB⟩ := aux
  obtain ⟨r,u⟩ := RDouble.choose hh (B:=U) la o.apart.symm
  rcases restriction hh tw u with rfl|rfl|rfl|rfl|rfl|rfl
  · exact u
  · exfalso
    apply off
    apply required reg hh hp e ⟨lo,tw,pair⟩ atB (r:=.d0101)
    rw [form_0101,atB.up,atB.lower]
    simpa [U,RDouble.fits,HighExact.Form.bits,OneLow.basis,combination,pairRows,Fin.sum_univ_succ] using u
  · exfalso
    apply no_upper_configuration hg hh e o la lc tw
    right
    rw [←D.mark_partner]
    simpa [U,RDouble.fits,HighExact.Form.bits,OneLow.basis,combination,pairRows,Fin.sum_univ_succ] using u
  · exfalso
    have eq : D.mark i = D.value p.i p.b + D.value q.i (!q.b) := by
      rw [←D.mark_partner]
      simpa [U,RDouble.fits,HighExact.Form.bits,OneLow.basis,combination,pairRows,Fin.sum_univ_succ] using u
    apply no_upper_plane hg hh e.same e.slot e.left o.apart la lc (companion e lc tw)
    exact .inl ⟨q.i,!q.b,lc,(add_comm _ _).trans (cancel_left eq)⟩
  · exact (pair ((paired_iff hh u la o.apart.symm).mpr rfl)).elim
  exfalso
  apply off
  apply required reg hh hp e ⟨lo,tw,pair⟩ atB (r:=.d1111)
  rw [form_1111,atB.up,atB.lower,atB.flag,←D.mark_partner,←D.mark_partner,add_assoc]
  simpa [U,RDouble.fits,HighExact.Form.bits,OneLow.basis,combination,pairRows,Fin.sum_univ_succ] using u

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.ordinary_cases
