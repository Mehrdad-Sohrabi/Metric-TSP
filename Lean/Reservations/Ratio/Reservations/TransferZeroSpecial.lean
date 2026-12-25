import Reservations.TransferZeroVertex
import Reservations.PaperZeroSmall

/-!
# Tight endpoints save a half unit

If a zero neighbor has positive boundary load, it contributes an
additional route to a pivot without contributing any boundary term.
At most four routes are available at the first vertex. This gives
the required three-half bound without enumerating tight configurations.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Paths Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {M j k i : J} {b : Bool} {K : Finset J} {Z : D.Family}

variable {R : Display V A}
variable (T : ZeroData Z) (reg : D.Regular) (hh : D.Distinct)
    [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ) (ex : TopExclusion D)
    (ready : T.Ready)

include reg hh in
theorem side_sum (ch : Chart D M R) (z : zeroOwner D j) (top : level D j = D.ht M) (d : Bool) :
    (∑ t, ind (via D M j d t)) ≤ 2 := by
  unfold ind
  rw [sum_boole]
  exact_mod_cast via_two reg hh ch z top d

theorem zero_net (z : zeroOwner D k) : T.net K k = 0 := by
  apply ite_eq_right
  exact fun h => h.1 z

include reg hh ex ready in
theorem save_neighbor (ch : Chart D M R) (z : zeroOwner D j) (top : level D j = D.ht M)
    (y : zeroOwner D k) (r : via D M j b k) : T.burden {j} ≤ 3/2 := by
  have bound (i : J) : 2 * T.net {j} i + ind (i=k) ≤
      ind (via D M j true i) + ind (via D M j false i) := by
    by_cases e : i = k
    · subst i
      rw [T.zero_net y,ind_oneP rfl,mul_zero,zero_add]
      cases b
      · rw [ind_oneP r]
        exact le_add_of_nonneg_left (ind_nonneg _)
      rw [ind_oneP r]
      exact le_add_of_nonneg_right (ind_nonneg _)
    rw [ind_zeroP e,add_zero]
    exact T.via_fee reg hh ex ready z top i
  have a := sum_le_sum (s:=univ) fun i _ => bound i
  have one : (∑ i : J, ind (i=k)) = 1 := by simp [ind]
  rw [sum_add_distrib,←mul_sum,one,sum_add_distrib] at a
  unfold burden
  linarith only [a,side_sum reg hh ch z top true,side_sum reg hh ch z top false]

include reg hh in
theorem tight_reaches (h : T.tightPair j k) (bound : T.burden {j} ≤ 2)
    (top : level D j = D.ht M) : ∃ b, via D M j b k := by
  obtain ⟨z,y,a,gt⟩ := h
  by_contra none
  have tk := adj_top a top
  have no (i : J) : ¬touched D {k} i := by
    rintro ⟨nz,t,mem,e⟩
    rw [mem_singleton.mp mem] at e
    have adjki : adj D k i := adj_symm e
    have ti := adj_top adjki tk
    have yes : D.Represented (D.mark i) :=
      Classical.byContradiction fun n => nz ⟨n,fun u => u M ti.symm⟩
    obtain ⟨b,used⟩ := use_some reg hh ti yes
    exact none ⟨b,a,.inr ⟨i,adjki,used⟩⟩
  have off : ¬ T.clash j k := fun ⟨i,_,hit,_⟩ => no i hit
  have e := T.separate_sum (adj_ne_self a) off
  have empty : T.burden {k} = 0 := by simp [burden,net,no]
  linarith only [gt,e,empty,bound]

include reg hh hg ex ready
theorem special_burden (h : T.specialNode j) : T.burden {j} ≤ 3/2 := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨M,high⟩ := top_exists reg hh hk.1
  have top : level D j = D.ht M := D.unique_top (D.height_top reg (hh.nz j)) high
  obtain ⟨W,R,ch⟩ := chart_full reg hh hg M
  obtain ⟨b,r⟩ := T.tight_reaches reg hh hk (T.single_vertex reg hh hg ex ready j hk.1) top
  exact T.save_neighbor reg hh ex ready ch hk.1 top hk.2.1 r

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.special_burden
