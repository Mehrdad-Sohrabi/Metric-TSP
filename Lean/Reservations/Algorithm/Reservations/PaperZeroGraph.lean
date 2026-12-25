import Reservations.PaperZeroSolve

/-!
# The geometric type-zero graph, grouped by the common top

The edge count is for unordered endpoint pairs. Distinctness of the
slots removes the extra slot index in every edge charge. The reduced
cut test splits over levels, since neighbors at different levels
never share an eligible vertex.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} (T : ZeroData Z)
    {j k : J} {r : J × Bool} {K N S : Finset J}

def adj (D : System I J A) (j k : J) := ∃ r, siteEdge D j k r

def ordinaryPairs (D : System I J A) (K : Finset J) : ℝ :=
  ∑ j ∈ K, ∑ k ∈ K, ind (adj D j k) / 2

def spread (D : System I J A) (K : Finset J) : Prop :=
  ∀ i ∈ K, ∀ j ∈ K, level D i = level D j

def core (D : System I J A) (K : Finset J) := K.filter fun j => ∃ k ∈ K,adj D j k

def doubleSide (D : System I J A) (j : J) := ∃ y, adj D j y ∧ D.Double y

theorem adj_symm (h : adj D j k) : adj D k j := by
  obtain ⟨r,e⟩ := h
  exact ⟨r,(siteEdge_symm _ _ _ _).mp e⟩

theorem not_loop (D : System I J A) (j : J) : ¬adj D j j := by
  rintro ⟨r,h⟩
  exact linked_irrefl D j (linked_of h.2)

theorem bill_off (off : ¬ adj D j k) : T.bill j k = 0 := by
  have no (r : J × Bool) : ¬siteEdge D j k r := fun h => off ⟨r,h⟩
  simp [bill,edge,no]

theorem bill_at (hh : D.Distinct) (on : siteEdge D j k r) : T.bill j k = T.edge j k r := by
  refine sum_eq_single_of_mem r (mem_univ r) ?_
  intro u _ ne
  have no : ¬siteEdge D j k u := by
    intro e
    obtain ⟨a,b⟩ := value_inj hh (add_left_cancel (e.2.symm.trans on.2))
    exact ne (Prod.ext a b)
  simp [edge,no]

theorem boundary_charge (hh : D.Distinct) (z : zeroOwner D k) (nz : ¬zeroOwner D j) :
    T.bill j k = ind (adj D j k) := by
  by_cases h : adj D j k
  · rw [ind_oneP h]
    obtain ⟨r,e⟩ := h
    rw [T.bill_at hh e]
    exact T.unit ⟨nz,z,e⟩
  rw [T.bill_off h,ind_zeroP h]

theorem top_exists (reg : D.Regular) (hh : D.Distinct) (z : zeroOwner D j) :
    ∃ M, D.Top (D.ht M) (D.mark j) := by
  by_contra h
  refine z.2 (fun i e => h ⟨i,?_⟩)
  rw [e]
  exact D.height_top reg (hh.nz _)

theorem cap_three (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (z : zeroOwner D j)
    (k : J) (r : J × Bool) : cost Z j k r ≤ 3 := by
  obtain ⟨M,top⟩ := top_exists reg hh z
  exact mass_three reg hh Z _ top z.1

theorem internal_at (hh : D.Distinct) (z : zeroOwner D j) (y : zeroOwner D k)
    (e : siteEdge D j k r) :
    T.bill j k = max (cost Z j k r / T.scale j) (cost Z j k r / T.scale k) := by
  rw [T.bill_at hh e]
  simp [edge,e,z,y]

theorem self_zero (j : J) : T.bill j j = 0 := T.bill_off (not_loop _ _)

theorem split_top (dis : Disjoint K N)
    (diff : ∀ j ∈ K,∀ k ∈ N,level D j ≠ level D k) :
    T.internal (K ∪ N) = T.internal K + T.internal N ∧
    (∀ j,T.net (K ∪ N) j = T.net K j + T.net N j) := by
  have off (j k : J) (h : level D j ≠ level D k) : T.bill j k = 0 :=
    T.bill_off (fun ⟨_,e⟩ => h e.1.symm)
  have one : (∑ j ∈ K,∑ k ∈ N,T.bill j k/2) = 0 := by
    refine sum_eq_zero fun j hj => sum_eq_zero fun k hk => ?_
    rw [off j k (diff _ hj _ hk),zero_div]
  have two : (∑ k ∈ N,∑ j ∈ K,T.bill k j/2) = 0 := by
    refine sum_eq_zero fun k hk => sum_eq_zero fun j hj => ?_
    rw [off _ _ (Ne.symm (diff _ hj _ hk)),zero_div]
  constructor
  · simp only [internal,sum_union dis,sum_add_distrib,one,two,add_zero,zero_add]
  intro j
  have either : touched D (K ∪ N) j ↔ touched D K j ∨ touched D N j := by
    simp only [touched,mem_union]
    grind
  by_cases left : touched D K j
  · have gap (y : J) (hy : y ∈ N) : level D j ≠ level D y := by
      obtain ⟨_,u,hu,r,e⟩ := left
      exact fun h => diff _ hu _ hy (e.1.trans h)
    have no : ¬touched D N j := fun ⟨_,y,hy,_,e⟩ => gap y hy e.1.symm
    have clear : (∑ y ∈ N,T.bill j y) = 0 := sum_eq_zero fun y hy => off _ _ (gap y hy)
    simp [net,either,left,no,sum_union dis,clear]
  by_cases right : touched D N j
  · have gap (y : J) (hy : y ∈ K) : level D j ≠ level D y := by
      obtain ⟨_,u,hu,r,e⟩ := right
      exact fun h => diff _ hy _ hu ((e.1.trans h).symm)
    have clear : (∑ y ∈ K,T.bill j y) = 0 := sum_eq_zero fun y hy => off _ _ (gap y hy)
    simp [net,either,left,right,sum_union dis,clear]
  simp [net,either,left,right]

theorem by_level (h : ∀ K : Finset J, (∀ k ∈ K,zeroOwner D k) → K.Nonempty → spread D K →
    T.internal K + ∑ j,T.net K j ≤ ∑ k ∈ K,T.room k) : T.Test := by
  intro K
  induction K using Finset.strongInductionOn with
  | _ K ih =>
    intro z
    by_cases non : K.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp non]
      simp [internal,net,touched]
    by_cases same : spread D K
    · exact h K z non same
    unfold spread at same
    push Not at same
    obtain ⟨j,hj,k,hk,diff⟩ := same
    let X := K.filter fun t => level D j = level D t
    let Y := K.filter fun t => level D j ≠ level D t
    have xs : X ⊆ K := filter_subset _ _
    have ys : Y ⊆ K := filter_subset _ _
    have x : X ⊂ K := ⟨xs,fun u => diff (mem_filter.mp (u hk)).2⟩
    have y : Y ⊂ K := ⟨ys,fun u => (mem_filter.mp (u hj)).2 rfl⟩
    have part : K = X ∪ Y := by ext; simp [X,Y]; tauto
    have dis : Disjoint X Y := disjoint_left.mpr fun t a b => (mem_filter.mp b).2 (mem_filter.mp a).2
    have gap : ∀ u ∈ X,∀ v ∈ Y,level D u ≠ level D v :=
      fun _ hu _ hv e => (mem_filter.mp hv).2 ((mem_filter.mp hu).2.trans e)
    obtain ⟨int,net'⟩ := T.split_top dis gap
    rw [part,int,sum_union dis]
    simp only [net',sum_add_distrib]
    linarith only [ih X x (fun _ hu => z _ (xs hu)),ih Y y (fun _ hv => z _ (ys hv))]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.by_level
