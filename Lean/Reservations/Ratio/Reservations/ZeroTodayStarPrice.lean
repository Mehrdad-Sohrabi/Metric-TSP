import Reservations.ZeroTodayPairedDual
import Reservations.ZeroTodayPairGrid

/-!
# §13. Coefficients at the represented neighbors of H*

The disjoint top orientations give the 9/4 ceiling for a double.
The independent upper mark also gives two for every single.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical Paths
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2900000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}

theorem Contact.paired (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (z : zeroOwner D j) (K : Contact Z j M q k)
    (ne : K.q.i ≠ K.slot) (dis : disjointAtZero D j k K.slot M K.bit)
    (free : ∀ s t v w : F,
      D.mark M ≠ D.plane K.q.i K.q.b s t + D.plane K.slot K.bit v w) :
    cost Z j k (K.slot,K.bit) ≤ 2 := by
  have a := K.at_edge reg hh z
  have no := ex _ K.q _ _ _ K.edge.2 K.edge.1.le
  have fr : D.Fresh (adjoin (D.mark K.q.k) (D.pairRows K.q.i K.slot K.q.b K.bit)) := by
    rcases Isolated.split_basis (D.pair_fresh hh ne K.q.b K.bit) (D.mark_below K.q.k)
      with ⟨w,h⟩|f
    · rw [K.tag,Isolated.expansion] at h
      exact (free (w 0) (w 1) (w 2) (w 3) h).elim
    exact f
  change 32 * mass Z j k K.slot K.bit ≤ _
  rw [mass,←mul_assoc,show (32:ℝ)*2=64 by norm_num]
  apply Rebate.paired_cost reg.complete a.earlier ne fr
  · intro x s hit
    have unpaid : ¬(Z k).protectedAt x s := fun pay => hit.2.2.2 (.inl pay)
    rw [K.prof] at unpaid
    have off := (live_uncovered z hit).2
    exact Rebate.ruled_out a ne (Isolated.eligible_of_pair a no hit.swap.2.1 unpaid
      (fun g => off (.inl g))) (fun t => off (.inr t))
  intro x s hit hit'
  rw [K.tag] at hit' ⊢
  exact dis x s (live_uncovered z hit) (live_uncovered z hit')

namespace Star
variable (S : Star D j M p)
    [Fintype I] {l : I → V × V} (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (ex : TopExclusion D)
include S reg hh hg

theorem disjoint (h : Higher D j M p) (edge : boundary D k j (i,d)) :
    disjointAtZero D j k i M d := by
  obtain ⟨q,y,b,_,pair⟩ := endpoint_used reg hh h.top edge
  have side : remRow D j M q = D.value y b + D.value i d := by
    rw [rem_edge edge.2.2,remRow,cancel_left pair]
  intro x s a e m
  obtain ⟨hi,hv,_⟩ := a.1.2.2.2
  by_cases same : y = i
  · subst y
    have w : x (D.value i b) = 0 := by
      by_cases b' : b = d
      · exact b'.symm ▸ hv
      rw [bool_neP b',←D.mark_partner,map_add,hi,hv,zero_add]
    exact a.2 (.inl ⟨a.1.1,M,q,h.top,
      by change x (remRow D j M q) = 0; rw [side,map_add,w,hv,zero_add],m⟩)
  have bad := S.no_both hh h.top a e m
  rcases S.singleton reg hh hg h edge.2.2 same side with u|u|u
  · exact bad.1 (u ▸ hi)
  · exact bad.2.1 (u ▸ hi)
  exact bad.2.2 (u ▸ hi)

include ex

theorem one_cost (h : Higher D j M p) (Z : D.Family) (edge : boundary D k j (i,d))
    (one : ¬twoSides D M k) : cost Z j k (i,d) ≤ 2 := by
  obtain ⟨q,used⟩ := endpoint_used reg hh h.top edge
  have off : ¬Paths.Uses D M k (!q) := by
    intro use'
    apply one
    intro d
    by_cases same : d = q
    · exact same.symm ▸ used
    exact (bool_neP same).symm ▸ use'
  obtain ⟨K⟩ := contact_of_arm hh Z (touched_at edge) used off
  obtain ⟨a,d'⟩ := Prod.mk.inj (edge_index hh edge.2.2 K.edge)
  subst i d
  have side : remRow D j M q = D.value K.q.i K.q.b + D.value K.slot K.bit :=
    Rebate.side_label (K.at_edge reg hh h.owner) K.tag K.side
  have lt := (K.at_edge reg hh h.owner).earlier.trans_eq (congrArg D.ht K.tag)
  by_cases ne : K.q.i = K.slot
  · rw [ne] at side
    exact partner_price reg hh Z h.owner h.top lt side
  exact K.paired reg hh ex h.owner ne (S.disjoint reg hh hg h edge) (S.free reg hh h ne side)

theorem all_cost (h : Higher D j M p) (Z : D.Family) (edge : boundary D k j (i,d)) :
    cost Z j k (i,d) ≤ 9/4 := by
  by_cases dual : twoSides D M k
  · have rev : D.height (remRow D j M (!p)) < D.height (remRow D j M (!(!p))) := by
      rw [Bool.not_not];exact h.low
    exact dual_paired reg hh Z h.top rev edge dual (S.disjoint reg hh hg h edge)
  exact (S.one_cost reg hh hg ex h Z edge dual).trans (by norm_num)

end Star
end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.Star.all_cost
