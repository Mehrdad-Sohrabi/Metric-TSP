import Reservations.TransferZeroSpecial

/-!
# The two sides of a tight pair

A tight endpoint has boundary load greater than one. Consequently
its represented neighbors reach both pivots, and the opposite zero
endpoint cannot itself route to both pivots.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Paths Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {M j k i : J} {b : Bool} {K : Finset J} {Z : D.Family}

variable [Fintype I] {l : I → V × V}
    (T : ZeroData Z) (reg : D.Regular) (hh : D.Distinct)
    (hg : Represents l D.raw univ) (ex : TopExclusion D) (ready : T.Ready)
    {V' : Type} {R : Display V' A}

theorem tightPair.flip (h : T.tightPair j k) : T.tightPair k j :=
  ⟨h.2.1,h.1,adj_symm h.2.2.1,by rw [pair_comm];exact h.2.2.2⟩

include reg hh hg ex ready in
theorem heavy (h : T.tightPair j k) : 1 < T.burden {j} := by
  have off : ¬T.clash j k := by
    rintro ⟨a,⟨_,u,hu,eu⟩,⟨_,v,hv,ev⟩,_⟩
    rw [mem_singleton.mp hu] at eu
    rw [mem_singleton.mp hv] at ev
    exact triangle hh _ _ _ (adj_neighbor h.2.2.1) (adj_neighbor (adj_symm ev)) (adj_neighbor eu)
  have t := T.special_burden reg hh hg ex ready (j:=k) ⟨j,tightPair.flip T h⟩
  linarith only [T.separate_sum (adj_ne_self h.2.2.1) off,h.2.2.2,t]

include reg hh ex ready
theorem reaches (ch : Chart D M R) (z : zeroOwner D j) (top : level D j = D.ht M)
    (large : 1 < T.burden {j}) (d : Bool) : ∃ i, touched D {j} i ∧ via D M j d i := by
  by_contra! no
  have point (i : J) : 2*T.net {j} i ≤ ind (via D M j (!d) i) := by
    by_cases h : touched D {j} i
    · have a := T.via_fee reg hh ex ready z top i
      have b := ind_zeroP (no i h)
      cases d <;> rw [b] at a <;> simpa using a
    rw [net,ite_eq_right h,mul_zero]
    exact ind_nonneg _
  have e := sum_le_sum (s:=univ) fun i _ => point i
  rw [← mul_sum] at e
  unfold burden at large
  linarith only [large,e,side_sum reg hh ch z top (!d)]

theorem single_side (ch : Chart D M R) (z : zeroOwner D j) (top : level D j = D.ht M)
    (large : 1 < T.burden {j}) (y : zeroOwner D k) (r : via D M j b k) :
    ¬via D M j (!b) k := by
  intro r'
  have point (i : J) : 2*T.net {j} i + 2* ind (i=k) ≤
      ind (via D M j true i) + ind (via D M j false i) := by
    by_cases eq : i = k
    · subst i
      rw [T.zero_net y,ind_oneP rfl]
      cases b <;> simp only [Bool.not_false,Bool.not_true] at r' <;> rw [ind_oneP r,ind_oneP r'] <;> norm_num
    rw [ind_zeroP eq,mul_zero,add_zero]
    exact T.via_fee reg hh ex ready z top i
  have e := sum_le_sum (s:=univ) fun i _ => point i
  have one : (∑ i : J, ind (i=k)) = 1 := by simp [ind]
  rw [sum_add_distrib,←mul_sum,←mul_sum,one,sum_add_distrib] at e
  unfold burden at large
  linarith only [large,e,side_sum reg hh ch z top true,side_sum reg hh ch z top false]

omit ex ready in
theorem contact (top : level D j = D.ht M) (h : touched D {j} i) :
    adj D j i ∧ ∃ d, Uses D M i d := by
  obtain ⟨nz,u,m,r,e⟩ := h
  rw [mem_singleton.mp m] at e
  have a : adj D j i := adj_symm ⟨r,e⟩
  have yes : D.Represented (D.mark i) :=
    Classical.byContradiction fun no => nz ⟨no,fun u => u M (adj_top a top).symm⟩
  exact ⟨a,use_some reg hh (adj_top a top) yes⟩

include hg in
theorem orientation (ch : Chart D M R) (h : T.tightPair j k) (top : level D j = D.ht M)
    (touch : adj D j i) (first : Uses D M i b) {r : J} (e : adj D j r) :
    ¬Uses D M r (!b) := by
  have back := adj_symm h.2.2.1
  have one : via D M k b j := ⟨back,Or.inr ⟨i,touch,first⟩⟩
  have opp := T.heavy reg hh hg ex ready (tightPair.flip T h)
  intro hit
  exact T.single_side reg hh ex ready ch h.2.1 (adj_top h.2.2.1 top) opp h.1 one
    ⟨back,Or.inr ⟨r,e,hit⟩⟩


end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.orientation
