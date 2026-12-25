import Reservations.TransferZeroRoutes

/-!
# Net charge from represented neighbors at one type-zero vertex

A flexible neighbor costs a half unit. A double neighbor or a
nonisolated represented neighbor reaches both pivots and costs
at most one unit. The two-pivot route bounds thus give at most two.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Paths Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {M j k i : J} {b : Bool} {K : Finset J} {Z : D.Family}


theorem use_some (reg : D.Regular) (hh : D.Distinct) (top : level D k = D.ht M)
    (yes : D.Represented (D.mark k)) : ∃ b, Uses D M k b := by
  obtain ⟨u,v,d,e,lo,eq⟩ := yes
  have same : u = M := D.inj ((D.unique_top
    (D.repr_top _ _ lo eq) (D.height_top reg (hh.nz _))).trans top)
  subst u
  exact ⟨d,v,e,lo,eq⟩

theorem via_both (reg : D.Regular) (hh : D.Distinct) (l : level D j = D.ht M)
    (a : adj D j k) (yes : D.Represented (D.mark k))
    (pay : D.Double k ∨ representedPath D k) (d : Bool) : via D M j d k := by
  have top := adj_top a l
  refine ⟨a,?_⟩
  rcases pay with dbl|path
  · obtain ⟨p⟩ := D.doubled hh dbl
    obtain ⟨v,f,lt,e⟩ := p.rep_any d
    have h : p.i = M := D.inj ((D.unique_top (D.repr_top _ _ lt e)
      (D.height_top reg (hh.nz _))).trans top)
    exact .inl ⟨v,f,lt.trans_eq (congrArg D.ht h),by rw [← h];exact e⟩
  obtain ⟨t,rep,r,e⟩ := path
  obtain ⟨b,hb⟩ := use_some reg hh top yes
  obtain ⟨c,hc⟩ := use_some reg hh (e.1.trans top) rep
  by_cases bd : b = d
  · exact .inl (bd ▸ hb)
  have cd : c = d := by
    obtain ⟨v,y,_,eq⟩ := hb
    obtain ⟨w,z,_,eq'⟩ := hc
    rw [Joint.opposed hh (cancel_left e.2) rfl eq eq',bool_neP bd,Bool.not_not]
  exact .inr ⟨t,⟨r,e⟩,cd ▸ hc⟩

variable (T : ZeroData Z)

theorem via_fee (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (ready : T.Ready) (z : zeroOwner D j) (l : level D j = D.ht M) (k : J) :
    2 * T.net {j} k ≤ ind (via D M j true k) + ind (via D M j false k) := by
  by_cases touch : touched D {j} k
  swap
  · rw [net,ite_eq_right touch,mul_zero]
    exact add_nonneg (ind_nonneg _) (ind_nonneg _)
  have e := touch
  obtain ⟨nz,u,m,r,h⟩ := e
  rw [mem_singleton.mp m] at h
  have a : adj D k j := ⟨r,h⟩
  have yes : D.Represented (D.mark k) :=
    Classical.byContradiction fun no => nz ⟨no,fun s => s M (h.1.symm.trans l).symm⟩
  rw [net,ite_eq_left touch,sum_singleton,T.boundary_charge hh z nz,ind_oneP a]
  by_cases pay : D.Double k ∨ representedPath D k
  · have d := via_both reg hh l (adj_symm a) yes pay
    rw [ind_oneP (d true),ind_oneP (d false)]
    linarith only [T.nn k]
  have dbl : ¬D.Double k := fun d => pay (.inl d)
  have quiet : ¬representedPath D k := fun p => pay (.inr p)
  have off : ¬StateTable.forced D k := by
    intro force
    have pc := force.resolve_left dbl
    cases Z k with
    | empty n => exact n yes
    | double P => exact dbl P.double
    | single p => exact ex _ p _ _ _ h.2 h.1.le pc
  rw [ready _ yes off quiet]
  obtain ⟨d,g⟩ := use_some reg hh (h.1.symm.trans l) yes
  have u : via D M j d k := ⟨adj_symm a,.inl g⟩
  cases d
  · rw [ind_oneP u]; linarith only [ind_nonneg (via D M j true k)]
  rw [ind_oneP u]; linarith only [ind_nonneg (via D M j false k)]

theorem single_vertex [Fintype I] (reg : D.Regular) (hh : D.Distinct)
    {l : I → V × V} (hg : Represents l D.raw univ) (ex : TopExclusion D)
    (ready : T.Ready) (j : J) (z : zeroOwner D j) : (∑ k,T.net {j} k) ≤ 2 := by
  obtain ⟨M,top⟩ := top_exists reg hh z
  obtain ⟨W,R,ch⟩ := chart_full reg hh hg M
  have e : level D j = D.ht M := D.unique_top (D.height_top reg (hh.nz j)) top
  have bound (b : Bool) : (∑ k, ind (via D M j b k)) ≤ 2 := by
    unfold ind
    rw [sum_boole]
    exact_mod_cast via_two reg hh ch z e b
  have w := sum_le_sum (s:=univ) fun k _ => T.via_fee reg hh ex ready z e k
  rw [← mul_sum,sum_add_distrib] at w
  linarith only [w,bound true,bound false]


end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.single_vertex
