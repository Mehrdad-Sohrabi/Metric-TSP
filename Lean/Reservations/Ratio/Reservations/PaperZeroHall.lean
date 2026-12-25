import Reservations.PaperZeroLocal

/-!
# Reduced cut test for the type-zero allocation

It is sufficient to inspect subsets of type-zero marks. For such a
subset, count each internal edge once and add the number of boundary
edges less the total capacity of the distinct represented neighbors.
Every touched neighbor receives at least one such edge in the count,
so omitting any of these neighbors can only relax the inequality.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} (T : ZeroData Z)
    {j k : J} {K N S : Finset J}

def bill (j k : J) := ∑ r, T.edge j k r

def internal (K : Finset J) := ∑ j ∈ K, ∑ k ∈ K, T.bill j k / 2

def touched (D : System I J A) (K : Finset J) (j : J) :=
  ¬zeroOwner D j ∧ ∃ k ∈ K, ∃ r, siteEdge D j k r

def net (K : Finset J) (j : J) :=
  if touched D K j then (∑ k ∈ K,T.bill j k) - T.room j else 0

def Test := ∀ K : Finset J, (∀ k ∈ K,zeroOwner D k) →
    T.internal K + ∑ j,T.net K j ≤ ∑ k ∈ K,T.room k

theorem bill_symm (j k : J) : T.bill j k = T.bill k j := by
  simp only [bill,T.edge_symm j k]

theorem bill_nonneg (j k : J) : 0 ≤ T.bill j k :=
  sum_nonneg fun _r _ => T.edge_nn _ _ _

theorem net_nonneg (z : ∀ k ∈ K,zeroOwner D k) (j : J) : 0 ≤ T.net K j := by
  unfold net
  split
  next h =>
    obtain ⟨nj,k,hk,r,e⟩ := h
    have h : boundary D j k r := ⟨nj,z k hk,e⟩
    have row : T.edge j k r ≤ T.bill j k :=
      single_le_sum (fun r _ => T.edge_nn _ _ _) (mem_univ r)
    have col : T.bill j k ≤ ∑ t ∈ K,T.bill j t :=
      single_le_sum (fun t _ => T.bill_nonneg _ _) hk
    linarith only [row,col,T.small j nj,T.unit h]
  exact le_rfl

theorem net_outside (nz : ¬zeroOwner D j) :
    (∑ k ∈ K,T.bill j k) - T.room j ≤ T.net K j := by
  unfold net
  split
  · exact le_rfl
  next off =>
    have h : (∑ k ∈ K,T.bill j k) = 0 := by
      refine sum_eq_zero fun k hk => sum_eq_zero fun r _ => ?_
      have no : ¬siteEdge D j k r := fun e => off ⟨nz,k,hk,r,e⟩
      simp [edge,no]
    rw [h]
    exact sub_nonpos.mpr (T.nn j)

theorem extend (z : ∀ k ∈ K,zeroOwner D k) (nz : ∀ j ∈ N, ¬zeroOwner D j) :
    (∑ j ∈ N,∑ k ∈ K,T.bill j k) - (∑ j ∈ N,T.room j) ≤ ∑ j,T.net K j := by
  rw [←sum_sub_distrib]
  exact (sum_le_sum fun j hj => T.net_outside (K:=K) (nz j hj)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ N) fun j _ _ => T.net_nonneg z j)

theorem split_sum (N K : Finset J) (nz : ∀ j ∈ N, ¬zeroOwner D j) (dis : Disjoint K N) :
    T.internal (K ∪ N) = T.internal K + ∑ j ∈ N,∑ k ∈ K,T.bill j k := by
  have off : (∑ j ∈ N,∑ k ∈ N,T.bill j k / 2) = 0 := by
    refine sum_eq_zero fun j hj => sum_eq_zero fun k hk => ?_
    simp [bill,edge,nz _ hj,nz _ hk]
  have flip : (∑ j ∈ K,∑ k ∈ N,T.bill j k / 2) = ∑ k ∈ N,∑ j ∈ K,T.bill k j / 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by rw [T.bill_symm j k]
  simp only [internal,sum_union dis,sum_add_distrib,off,flip]
  simp only [← Finset.sum_div]
  ring

theorem rewrite_demand (S : Finset J) :
    (∑ e : J × J × J × Bool, if e.1 ∈ S ∧ e.2.1 ∈ S then T.routeData.demand e else 0) =
    T.internal S := by
  have f (j k : J) : (∑ r : J × Bool, if j ∈ S ∧ k ∈ S then
      T.routeData.demand (j,k,r) else 0) =
      if j ∈ S then if k ∈ S then T.bill j k / 2 else 0 else 0 := by
    by_cases a : j ∈ S <;> by_cases b : k ∈ S <;>
      simp [a,b,bill,Routing.Scheme.demand,routeData,Finset.sum_div]
  rw [Fintype.sum_prod_type]
  unfold internal
  have row (j : J) : (∑ e : J × J × Bool, if j ∈ S ∧ e.1 ∈ S then
        T.routeData.demand (j,e) else 0) =
      if j ∈ S then ∑ k ∈ S,T.bill j k / 2 else 0 := by
    rw [Fintype.sum_prod_type]
    simp only [f]
    by_cases a : j ∈ S <;> simp [a]
  simp only [row]
  simp

theorem fits (test : T.Test) : T.routeData.Fits := by
  intro S
  change (∑ e : J × J × J × Bool, if e.1 ∈ S ∧ e.2.1 ∈ S then T.routeData.demand e else 0) ≤
    ∑ j ∈ S,T.room j
  let K := S.filter (zeroOwner D)
  let N := S.filter (fun j => ¬ zeroOwner D j)
  have z : ∀ j ∈ K,zeroOwner D j := fun _ h => (mem_filter.mp h).2
  have nz : ∀ j ∈ N,¬zeroOwner D j := fun _ h => (mem_filter.mp h).2
  have dis : Disjoint K N := disjoint_left.mpr fun j a b => nz j b (z j a)
  have partition : S = K ∪ N := by
    ext j
    simp [K,N]
    tauto
  rw [T.rewrite_demand,partition,T.split_sum N K nz dis,sum_union dis]
  linarith only [test K z,T.extend z nz]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.fits
