import Reservations.ZeroTodayRows
import Reservations.ZeroTodayUniqueness
import Reservations.ZeroTodayContact

/-!
# §13. Completing the 17/8 capacity row

At a tight pair, one endpoint has at least two distinct contacts, all
using the same arm. Its neighbor is in E. The geometric obstruction
to the 9/4 price cannot hold at both contacts.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical Paths
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3400000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k y i w M : J} {p b : Bool}

theorem seed_ready (Z : D.Family) : (seed Z).Ready := by
  unfold seed
  apply configure_ready

theorem two_touches (hh : D.Distinct) (T : ZeroData Z) (z : zeroOwner D j)
    (large : 1 < T.burden {j}) : ∃ y w, touched D {j} y ∧ touched D {j} w ∧ y ≠ w := by
  have pos : 0 < ∑ i, T.net {j} i := lt_trans zero_lt_one large
  have some_pos : ∃ y, 0 < T.net {j} y := by
    by_contra! no
    exact pos.not_ge (sum_nonpos fun i _ => no i)
  obtain ⟨y,hy⟩ := some_pos
  have hit : touched D {j} y := by
    by_contra no
    rw [net,ite_eq_right no] at hy
    exact (lt_irrefl _) hy
  by_contra! no
  have unique : T.burden {j} = T.net {j} y := by
    unfold burden
    apply sum_eq_single_of_mem y (mem_univ y)
    intro k _ ne
    exact ite_eq_right (fun h => ne (no k y h hit))
  have adjy : adj D y j := by
    obtain ⟨_,u,mem,r,e⟩ := hit
    rw [mem_singleton.mp mem] at e
    exact ⟨r,e⟩
  rw [unique,net,ite_eq_left hit,sum_singleton,T.boundary_charge hh z hit.1,ind_oneP adjy] at large
  linarith only [large,T.nn y]

/-- A contact includes the genuine singleton and its owner's actual profile. -/
structure Contact (Z : D.Family) (j M : J) (p : Bool) (y : J) where
  q : D.SinglePair y
  slot : J
  bit : Bool
  tag : q.k = M
  side : q.c = p
  prof : Z y = .single q
  nz : ¬zeroOwner D y
  edge : siteEdge D y j (slot,bit)

theorem contact_of_arm (hh : D.Distinct) (Z : D.Family)
    (hit : touched D {j} y)
    (used : Paths.Uses D M y p) (off : ¬Paths.Uses D M y (!p)) :
    Nonempty (Contact Z j M p y) := by
  obtain ⟨nz,t,m,⟨slot,bit⟩,edge⟩ := hit
  rw [mem_singleton.mp m] at edge
  cases a : Z y with
  | empty n =>
    obtain ⟨l,d,lt,h⟩ := used
    exact (n ⟨M,l,p,d,lt,h⟩).elim
  | double P =>
    obtain ⟨l,d,ld,h⟩ := P.rep_any (!p)
    have eq : P.i = M := D.inj (D.unique_top (D.repr_top _ _ ld h) used.top)
    rw [eq] at ld h
    exact (off ⟨l,d,ld,h⟩).elim
  | single q =>
    obtain ⟨l,d,ld,h⟩ := used
    obtain ⟨id,key,_,_⟩ := single_rep hh q ld h
    exact ⟨⟨q,slot,bit,id.symm,key.symm,a,nz,edge⟩⟩

namespace Contact
variable (K : Contact Z j M p y)

theorem at_edge (reg : D.Regular) (hh : D.Distinct) (z : zeroOwner D j) :
    Isolated.Boundary K.q j K.slot K.bit := by
  have lev : level D y = D.ht K.q.k :=
    D.unique_top (D.height_top reg (hh.nz y)) (Isolated.top_owner K.q)
  have top : D.Top (D.ht K.q.k) (D.mark j) := by
    rw [←lev,←K.edge.1]
    exact D.height_top reg (hh.nz j)
  exact ⟨top,(shared_below reg hh K.edge.2 K.edge.1).trans_eq lev,z.1,K.edge.2⟩

theorem dominated (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (z : zeroOwner D j) :
    cost Z j y (K.slot,K.bit) ≤ 32 * Rebate.amount K.q K.slot K.bit := by
  have a := K.at_edge reg hh z
  have no := ex _ K.q _ _ _ K.edge.2 K.edge.1.le
  change 32 * mass Z j y K.slot K.bit ≤ _
  rw [mass_symm,mass,←mul_assoc,show (32:ℝ)*2=64 by norm_num]
  apply Rebate.subevent a no
  intro x s hit
  have unpay : ¬(Z y).protectedAt x s := fun pay => hit.2.2.1 (.inl pay)
  rw [K.prof] at unpay
  have off : ¬(full D j x ∨ D.TripleEvent x s j) :=
    fun ev => hit.2.2.2 (.inr (.inl ⟨no_code z.1,ev⟩))
  exact ⟨hit.2.1,unpay,fun t => off (.inl t),fun t => off (.inr t)⟩

include K in
theorem choose (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (z : zeroOwner D j) (one : ¬twice D (remRow D j M p))
    (same : D.height (remRow D j M p) = D.height (remRow D j M (!p)))
    (L : Contact Z j M p w) (distinct : y ≠ w) :
    ∃ a r, boundary D a j r ∧ cost Z j a r ≤ 9/4 := by
  by_cases left : cost Z j y (K.slot,K.bit) ≤ 9/4
  · exact ⟨y,_,⟨K.nz,z,K.edge⟩,left⟩
  by_cases right : cost Z j w (L.slot,L.bit) ≤ 9/4
  · exact ⟨w,_,⟨L.nz,z,L.edge⟩,right⟩
  have a := K.at_edge reg hh z
  have b := L.at_edge reg hh z
  have u := Rebate.obstruction reg.complete hh a K.tag
    ((not_le.mp left).trans_le (K.dominated reg hh ex z))
  have v := Rebate.obstruction reg.complete hh b L.tag
    ((not_le.mp right).trans_le (L.dominated reg hh ex z))
  exact (no_bad_pair reg hh one same u.1 v.1
    (Rebate.upper_distinct hh distinct K.tag K.side L.tag L.side)
    (Rebate.side_label a K.tag K.side) (Rebate.side_label b L.tag L.side) u.2 v.2).elim

end Contact

variable [Fintype I] {l : I → V × V}
    (reg : D.Regular) (hh : D.Distinct) (hg : Represents l D.raw univ) (ex : TopExclusion D)
include reg hh hg ex

theorem discount (Z : D.Family) : Discount Z := by
  intro j z _ _ _ near
  obtain ⟨k,h,ek⟩ := near
  obtain ⟨M,top⟩ := top_exists reg hh z
  have lev : level D j = D.ht M := D.unique_top (D.height_top reg (hh.nz j)) top
  obtain ⟨W,R,ch⟩ := chart_full reg hh hg M
  let T := seed Z
  have ready := seed_ready Z
  have large := T.heavy reg hh hg ex ready h
  obtain ⟨y,w,hit,hit',distinct⟩ := two_touches hh T z large
  obtain ⟨ja,p,used⟩ := contact reg hh lev hit
  have used' := T.same_use reg hh hg ex ready ch h lev ja used hit'
  have no {r : J} (e : adj D j r) : ¬ Paths.Uses D M r (!p) :=
    T.orientation reg hh hg ex ready ch h lev ja used e
  obtain ⟨K⟩ := contact_of_arm hh Z hit used (no ja)
  obtain ⟨L⟩ := contact_of_arm hh Z hit' used' (no (contact reg hh lev hit').1)
  obtain ⟨⟨i,b⟩,link⟩ := adj_symm h.2.2.1
  obtain ⟨one,same⟩ := E_arms reg hh h.2.1 z (exceptional_shape ek) link top p
  exact K.choose reg hh ex z one same L distinct

theorem tests_of_high (high : (chart Z (fun _ => 0)).Positive) : LocalTests Z :=
  local_of_price_rows reg hh (discount reg hh hg ex Z) high

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.discount
#print axioms Reservations.Selection.System.Transfer.ZeroData.tests_of_high
