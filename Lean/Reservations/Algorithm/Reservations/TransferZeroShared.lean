import Reservations.TransferZeroClash

/-!
# The disconnected pair sharing an eligible neighbor

Only one eligible neighbor can be shared. The second vertex cannot
route a boundary charge to the opposite pivot, so its total charge
is at most one. Restoring the half unit at the shared neighbor
leaves a combined burden at most three.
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
    {R : Display V A} {x y a c t : J}


theorem one_overlap (jx : j ≠ x) (one : ∀ t, touched D {j} t → touched D {x} t → t = a) :
    T.burden {j,x} ≤ T.burden {j} + T.burden {x} + 1/2 := by
  have point (i : J) : T.net {j,x} i ≤ T.net {j} i + T.net {x} i + 1/2 * ind (i=a) := by
    have both : touched D {j,x} i ↔ touched D {j} i ∨ touched D {x} i := by
      simp only [touched,mem_insert,mem_singleton]
      grind
    have clear {b : J} (nz : ¬zeroOwner D i) (no : ¬touched D {b} i) : T.bill i b = 0 :=
      T.bill_off fun e => no ⟨nz,b,mem_singleton_self _,e⟩
    have nn : 0 ≤ 1/2 * ind (i=a) := mul_nonneg (by norm_num) (ind_nonneg _)
    by_cases left : touched D {j} i
    · by_cases right : touched D {x} i
      · rw [ind_oneP (one i left right)]
        simp only [net,both,left,right,or_self,↓reduceIte,sum_insert (notMem_singleton.mpr jx),sum_singleton]
        linarith only [T.small i left.1]
      simp only [net,both,left,right,true_or,↓reduceIte,sum_insert (notMem_singleton.mpr jx),
        sum_singleton,clear left.1 right,add_zero]
      exact le_add_of_nonneg_right nn
    by_cases right : touched D {x} i
    · simp only [net,both,left,right,false_or,↓reduceIte,sum_insert (notMem_singleton.mpr jx),
        sum_singleton,clear right.1 left,zero_add]
      exact le_add_of_nonneg_right nn
    simp only [net,both,left,right,or_self,↓reduceIte,zero_add]
    exact nn
  have e := sum_le_sum (s:=univ) fun i _ => point i
  have u : (∑ i : J, ind (i=a)) = 1 := by simp [ind]
  rw [sum_add_distrib,←mul_sum,u,sum_add_distrib,mul_one] at e
  exact e

include reg hh hg ex ready

theorem shared_burden (s : T.specialNode j) (x0 : zeroOwner D x)
    (jx : j ≠ x) (off : ¬adj D j x) (clash : T.clash j x) :
    T.burden {j,x} ≤ 3 := by
  have bound := T.special_burden reg hh hg ex ready s
  obtain ⟨k,h⟩ := s
  obtain ⟨M,high⟩ := top_exists reg hh h.1
  have top : level D j = D.ht M := D.unique_top (D.height_top reg (hh.nz j)) high
  obtain ⟨W,R,ch⟩ := chart_full reg hh hg M
  obtain ⟨a,ja,xa,pos⟩ := clash
  obtain ⟨e,b,first⟩ := contact reg hh top ja
  have e' : adj D x a := by
    obtain ⟨_,t,m,r⟩ := xa
    rw [mem_singleton.mp m] at r
    exact adj_symm r
  have xt := adj_top (adj_symm e') (adj_top e top)
  have one : ∀ t, touched D {j} t → touched D {x} t → t = a := by
    intro t jt xtouch
    have f := (contact reg hh xt xtouch).1
    exact T.unique_touch reg hh hg ex ready ch h top e first x0 jx e' xt jt f
  have cap : T.burden {x} ≤ 1 := by
    by_contra! bad
    obtain ⟨t,xtouch,xr⟩ := T.reaches reg hh ex ready ch x0 xt bad (!b)
    exact T.forbid_clash reg hh hg ex ready ch h top e first pos x0 jx off e' xt xtouch xr
  linarith only [bound,cap,T.one_overlap jx one]


end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.shared_burden
