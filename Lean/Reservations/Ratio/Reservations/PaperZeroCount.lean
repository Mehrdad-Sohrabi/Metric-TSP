import Reservations.PaperZeroGraph

/-!
# Counting boundary edges against represented vertices

For a common marked top augment the chosen type-zero vertices by the
represented neighbors and by every nonisolated represented vertex at
that level. Each added vertex has at least one pivot edge. It also
has either another pivot edge, an internal represented edge, or a
half-unit of eligible capacity. This gives the second bound of the
manuscript's incidence count without any connectedness assumption.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} (T : ZeroData Z)
    {j k M : J} {r : J × Bool} {K N S : Finset J}

def degree (D : System I J A) (S : Finset J) (j : J) := ∑ k ∈ S,ind (adj D j k)
def incidences (D : System I J A) (S : Finset J) := ∑ j ∈ S,degree D S j
def links (D : System I J A) (M j : J) := ∑ b : Bool,ind (D.slotRow (D.mark j + D.value M b))

def outer (D : System I J A) (M : J) (K : Finset J) :=
  univ.filter fun j => level D j = D.ht M ∧ D.Represented (D.mark j) ∧
    (touched D K j ∨ representedPath D j)

def Ready := ∀ j, D.Represented (D.mark j) → ¬ StateTable.forced D j →
    ¬ representedPath D j → T.room j = 1/2

def atTop (D : System I J A) (M : J) (K : Finset J) := ∀ j ∈ K, level D j = D.ht M

def SparseMarked (D : System I J A) :=
  ∀ M K, atTop D M K → 2 ≤ K.card → incidences D K + 4 ≤ 3 * (K.card : ℝ)

def SparsePivots (D : System I J A) :=
  ∀ M K, atTop D M K →
    incidences D K + 2 * (∑ j ∈ K, links D M j) ≤ 3 * (K.card : ℝ) + 2

theorem marked_level (reg : D.Regular) (hh : D.Distinct) (z : ∀ j ∈ K,zeroOwner D j)
    (non : K.Nonempty) (same : spread D K) : ∃ M, atTop D M K := by
  obtain ⟨i,hi⟩ := non
  obtain ⟨M,top⟩ := top_exists reg hh (z _ hi)
  exact ⟨M,fun j hj => (same _ hj _ hi).trans
    (D.unique_top (D.height_top reg (hh.nz _)) top)⟩

theorem outer_mem (h : j ∈ outer D M K) :
    level D j = D.ht M ∧ D.Represented (D.mark j) ∧ (touched D K j ∨ representedPath D j) :=
  (mem_filter.mp h).2

theorem touch_mem (_z : ∀ j ∈ K,zeroOwner D j) (top : atTop D M K)
    (h : touched D K j) : j ∈ outer D M K := by
  have touch := h
  obtain ⟨nz,k,hk,r,e⟩ := h
  have a : level D j = D.ht M := e.1.symm.trans (top _ hk)
  exact mem_filter.mpr ⟨mem_univ _,a,Classical.byContradiction fun no => nz ⟨no,fun u => u M a.symm⟩,.inl touch⟩

theorem degree_one (on : k ∈ K) (e : adj D j k) : 1 ≤ degree D K j := by
  have h : ind (adj D j k) ≤ degree D K j :=
    single_le_sum (fun y _ => ind_nonneg _) on
  rwa [ind_oneP e] at h

theorem outer_degree (h : j ∈ outer D M K) (path : representedPath D j) :
    1 ≤ degree D (outer D M K) j := by
  obtain ⟨k,y,r,e⟩ := path
  have b := outer_mem h
  have mem : k ∈ outer D M K := mem_filter.mpr ⟨mem_univ _,e.1.trans b.1,y,
    .inr ⟨j,b.2.1,r,(siteEdge_symm _ _ _ _).mp e⟩⟩
  exact degree_one mem ⟨r,e⟩

theorem pivot_link (reg : D.Regular) (hh : D.Distinct) (top : level D j = D.ht M)
    {u t : J} {d v : Bool} (lt : D.ht t < D.ht u)
    (e : D.mark j = D.value u d + D.value t v) : D.slotRow (D.mark j + D.value M d) := by
  have same : u = M := D.inj ((D.unique_top (D.repr_top _ _ lt e)
    (D.height_top reg (hh.nz _))).trans top)
  subst u
  exact ⟨t,v,cancel_right (e.trans (add_comm _ _))⟩

theorem outer_links (reg : D.Regular) (hh : D.Distinct) (h : j ∈ outer D M K) :
    1 ≤ links D M j := by
  have a := outer_mem h
  obtain ⟨u,t,d,v,lt,e⟩ := a.2.1
  have link := pivot_link reg hh a.1 lt e
  rw [← ind_oneP link]
  exact single_le_sum (fun _ _ => ind_nonneg _) (mem_univ d)

theorem double_links (reg : D.Regular) (hh : D.Distinct) (h : j ∈ outer D M K)
    (dbl : D.Double j) : links D M j = 2 := by
  obtain ⟨p⟩ := D.doubled hh dbl
  have both (d : Bool) : D.slotRow (D.mark j + D.value M d) := by
    obtain ⟨t,v,lt,e⟩ := p.rep_any d
    exact pivot_link reg hh (outer_mem h).1 lt e
  rw [links,Fintype.sum_bool,ind_oneP (both true),ind_oneP (both false)]
  norm_num

theorem outer_fee (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (ready : T.Ready) (h : j ∈ outer D M K) :
    3 + ind (D.Double j) ≤ degree D (outer D M K) j + 2*links D M j +
      2*(if touched D K j then T.room j else 0) := by
  have deg : 0 ≤ degree D (outer D M K) j := sum_nonneg fun _ _ => ind_nonneg _
  have pos : 0 ≤ (if touched D K j then T.room j else 0) := by split; exact T.nn _; exact le_rfl
  by_cases dbl : D.Double j
  · rw [ind_oneP dbl,double_links reg hh h dbl]
    linarith
  rw [ind_zeroP dbl]
  have lk := outer_links reg hh h
  by_cases path : representedPath D j
  · linarith only [lk,outer_degree h path,pos]
  have tick := ((outer_mem h).2.2).resolve_right path
  have rep := (outer_mem h).2.1
  have un : ¬StateTable.forced D j := by
    intro f
    have paired := f.resolve_left dbl
    obtain ⟨_,k,hk,r,e⟩ := tick
    cases Z j with
    | empty no => exact no rep
    | double p => exact dbl p.double
    | single p => exact ex _ p k _ _ e.2 e.1.le paired
  rw [ite_eq_left tick,ready j rep un path]
  linarith only [deg,lk]

theorem pivot_free (z : ∀ j ∈ K,zeroOwner D j) :
    Disjoint K (outer D M K) :=
  disjoint_left.mpr fun _ i j => (z _ i).1 (outer_mem j).2.1

theorem net_degree (hh : D.Distinct) (z : ∀ j ∈ K,zeroOwner D j) (h : j ∈ outer D M K) :
    T.net K j = degree D K j - (if touched D K j then T.room j else 0) := by
  have nz : ¬zeroOwner D j := fun u => u.1 (outer_mem h).2.1
  unfold net
  split
  · congr 1
    exact sum_congr rfl fun k hk => T.boundary_charge hh (z k hk) nz
  next no =>
    have empty : degree D K j = 0 := by
      refine sum_eq_zero fun k hk => ind_zeroP ?_
      exact fun e => no ⟨nz,k,hk,e⟩
    rw [empty,sub_zero]

theorem incidences_union (dis : Disjoint K N) :
    incidences D (K ∪ N) = incidences D K + incidences D N + 2 * ∑ j ∈ N,degree D K j := by
  have flip : (∑ j ∈ K,degree D N j) = ∑ j ∈ N,degree D K j := by
    unfold degree
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => congrArg ind ?_
    exact propext ⟨adj_symm,adj_symm⟩
  have split (j : J) : degree D (K ∪ N) j = degree D K j + degree D N j := sum_union dis
  simp only [incidences,split,sum_union dis,sum_add_distrib,flip]
  ring

theorem count (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (ready : T.Ready) (sparse : SparsePivots D) (z : ∀ j ∈ K,zeroOwner D j)
    (top : atTop D M K) :
    incidences D K + 2 * (∑ j,T.net K j) + ∑ j ∈ outer D M K,ind (D.Double j)
      ≤ 3 * (K.card : ℝ) + 2 := by
  let U := outer D M K
  have dis : Disjoint K U := pivot_free z
  have a : atTop D M (K ∪ U) := fun j hj =>
    (mem_union.mp hj).elim (top j) fun hu => (outer_mem hu).1
  have sp := sparse _ _ a
  rw [incidences_union dis,card_union_of_disjoint dis,sum_union dis,Nat.cast_add] at sp
  have use := sum_le_sum (s:=U) fun j h => T.outer_fee reg hh ex ready h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,sum_const,nsmul_eq_mul] at use
  have raw : (∑ j,T.net K j) = ∑ j ∈ U,T.net K j := by
    exact (sum_subset (subset_univ U) fun j _ no => by
      have off : ¬touched D K j := fun h => no (touch_mem z top h)
      simp [net,off]).symm
  have total : (∑ j,T.net K j) = (∑ j ∈ U,degree D K j) -
      ∑ j ∈ U, if touched D K j then T.room j else 0 := by
    rw [raw,←sum_sub_distrib]
    exact sum_congr rfl fun j hj => T.net_degree hh z hj
  have pos : 0 ≤ ∑ j ∈ K,links D M j := sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  change _ + _ + (∑ j ∈ U,ind (D.Double j)) ≤ _
  unfold incidences at *
  linarith only [sp,use,total,pos]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.count
