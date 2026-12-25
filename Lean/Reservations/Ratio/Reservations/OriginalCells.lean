import Reservations.TreePrescription
import Reservations.MergerLevels

/-!
# Every transversal of the common links is a spanning tree

A free label is taken from the zero-price part of the input Kruskal
tree. A paid link admits all interval labels between its two children.
We prove the merger property simultaneously for all these choices on
each original cell, and the exact global cardinality.
-/
noncomputable section
namespace Reservations.Grid
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2400000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {K : Labels n}

namespace Link
def interval : Link d → Labels n
  | .free e _ => {e}
  | .paid a => a.labels ∩ d.F (a.parent.level+1)

theorem chosen (l : Link d) : l.cheapest ∈ l.interval := by
  cases l with
  | free e he => exact mem_singleton_self e
  | paid a =>
    refine mem_inter.mpr ⟨a.cheapest.1,mem_filter.mpr ⟨off_label a.sep a.cheapest.1,?_⟩⟩
    change c a.least < d.s (a.parent.level+1)
    rw [d.upper]
    exact a.range.2

theorem minimal {l : Link d} {e : Label n} (h : e ∈ l.interval) : c l.cheapest ≤ c e := by
  cases l with
  | free f hf =>
    have : e = f := mem_singleton.mp h
    subst e
    exact le_rfl
  | paid a => exact a.cheapest.2 _ (mem_inter.mp h).1

theorem onEdge_sub {R : d.Region} {u v : Fin R.children.card}
    (h : s(u,v) ∈ R.fullEdges) :
    (paid (Adjacency.onEdge R s(u,v) h)).interval ⊆ betweenEdges (R.childAt u) (R.childAt v) := by
  let a := Adjacency.onEdge R s(u,v) h
  have eq : s(a.U,a.V) = s(R.childAt u,R.childAt v) := Adjacency.onEdge_pair h
  intro e he
  have hh : e ∈ betweenEdges a.U a.V := (mem_inter.mp he).1
  obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp hh).2
  rcases Sym2.eq_iff.mp eq with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact mem_betweenEdges_pair.mpr (.inl ⟨h₁ ▸ hi,h₂ ▸ hj⟩)
  exact mem_betweenEdges_pair.mpr (.inr ⟨h₂ ▸ hj,h₁ ▸ hi⟩)
end Link

namespace TreeFamily
variable (A : TreeFamily L) (K : Labels n)

def zeros (c : Vec n) (K : Labels n) := K.filter fun e => c e = 0

def common : Prescription d :=
  A.prescribe (zeros c K) fun _ h => (mem_filter.mp h).2

def pool (i : Fin (A.common K).count) := ((A.common K).link i).interval

theorem slot_paid (j : A.Slot) : ∃ i, (A.common K).link i = .paid (A.adj j) := by
  refine ⟨(A.decode (zeros c K)).symm (.inl j),?_⟩
  simp only [common,prescribe,Equiv.apply_symm_apply,entry]

theorem slot_free {e} (he : e ∈ K) (hz : c e = 0) :
    ∃ i, A.pool K i = {e} := by
  let j : ↥(zeros c K) := ⟨e,mem_filter.mpr ⟨he,hz⟩⟩
  refine ⟨(A.decode (zeros c K)).symm (.inr j),?_⟩
  simp only [pool,common,prescribe,Equiv.apply_symm_apply,entry,Link.interval,j]

theorem merger_step (R : d.Region)
    (h : ∀ U ∈ R.children, Merger (A.pool K) U) : Merger (A.pool K) R.P := by
  have eq : (univ.biUnion R.childAt) = R.P := by
    ext v
    rw [mem_biUnion]
    constructor
    · exact fun ⟨i,_,hi⟩ => (R.mem_children.mp (R.childAt_mem i)).2 hi
    intro hv
    obtain ⟨U,hU,hu⟩ := R.children_cover hv
    obtain ⟨i,rfl⟩ := R.childAt_onto hU
    exact ⟨i,mem_univ _,hu⟩
  rw [← eq]
  have ht := R.two_children
  refine Merger.grow (edgeGraph (A.chosen R).edges) univ R.childAt
    ⟨⟨0,by omega⟩,mem_univ _⟩ (fun a _ b _ => (A.chosen R).reach a b)
    (fun _ _ b _ => mem_univ _) ?_ (fun i _ => h _ (R.childAt_mem i)) ?_
  · exact fun a _ b _ ne => R.children_disjoint (R.childAt_mem a) (R.childAt_mem b)
      (R.childAt_inj.ne ne)
  intro u _ v _ he
  have hm := (edgeGraph_adj.mp he).1
  obtain ⟨i,hi⟩ := A.slot_paid K ⟨R,s(u,v),hm⟩
  refine ⟨i,?_⟩
  rw [pool,hi]
  exact Link.onEdge_sub ((A.chosen R).full.sub hm)

variable {K}

theorem merger_cell (hc : IsMetric c) (hK : IsKruskal (-c) K)
    {j : ℤ} {U : Piece n} (h : d.Cell j U) : Merger (A.pool K) U :=
  d.by_regions hc K _ (fun _ _ hU hz => Bands.free_merger hK hU hz
    (fun _ he => A.slot_free K he)) (A.merger_step K) _ _ h

theorem merger (hn : 1 ≤ n) (hc : IsMetric c) (hK : IsKruskal (-c) K) :
    Merger (A.pool K) univ := by
  obtain ⟨_,h⟩ := d.top_cell hn
  exact A.merger_cell hc hK h

theorem pool_off (hK : IsKruskal (-c) K) (i) {e} (he : e ∈ A.pool K i) : ¬e.IsDiag := by
  unfold pool common at he
  change e ∈ (A.entry (zeros c K) (fun _ h => (mem_filter.mp h).2) (A.decode (zeros c K) i)).interval at he
  cases hv : A.decode (zeros c K) i with
  | inl j =>
    rw [hv] at he
    exact (mem_filter.mp (off_label (A.adj j).sep (mem_inter.mp he).1)).2
  | inr f =>
    rw [hv] at he
    have eq : e = f.val := mem_singleton.mp he
    rw [eq]
    exact hK.1.1 _ (mem_filter.mp f.property).1

theorem pool_nonempty (K : Labels n) (i) : ((A.common K).link i).cheapest ∈ A.pool K i :=
  Link.chosen _

theorem count (hc : IsMetric c) (hK : IsKruskal (-c) K) :
    (A.common K).count = K.card := by
  let plus := K.filter fun e => 0 < c e
  have eq : plus = (univ : Finset d.Region).biUnion (fun R => R.purchases K) := by
    ext e
    rw [mem_biUnion]
    constructor
    · intro he
      obtain ⟨h,hp⟩ := mem_filter.mp he
      obtain ⟨R,hr⟩ := Bands.Region.bought (d := d) hK h hp
      exact ⟨R,mem_univ _,hr⟩
    rintro ⟨R,_,h⟩
    obtain ⟨⟨h,hp,_⟩,_⟩ := R.mem_buys.mp h
    exact mem_filter.mpr ⟨h,hp⟩
  have dis : (↑(univ : Finset d.Region) : Set _).PairwiseDisjoint (fun R : d.Region => R.purchases K) :=
    fun _ _ _ _ ne => Bands.Region.buys_disjoint ne K
  have plus_count : Fintype.card A.Slot = plus.card := by
    rw [eq,card_biUnion dis]
    unfold Slot
    rw [Fintype.card_sigma]
    refine sum_congr rfl fun R _ => ?_
    rw [Fintype.card_coe]
    exact Nat.add_right_cancel ((A.chosen R).size.trans (R.purchases_card hK).symm)
  have split : plus ∪ zeros c K = K := by
    ext e
    simp only [plus,zeros,mem_union,mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun he =>
      (hc.nonneg e).eq_or_lt.elim (fun h => .inr ⟨he,h.symm⟩) (fun h => .inl ⟨he,h⟩)⟩
  have hd : Disjoint plus (zeros c K) := disjoint_left.mpr fun _ h h' =>
    (mem_filter.mp h).2.ne' (mem_filter.mp h').2
  change Fintype.card (A.Slot ⊕ ↥(zeros c K)) = _
  rw [Fintype.card_sum,Fintype.card_coe,plus_count,← card_union_of_disjoint hd,split]

theorem size (hn : 1 ≤ n) (hc : IsMetric c) (hK : IsKruskal (-c) K) :
    (A.common K).count + 1 = n := by
  rw [A.count hc hK,hK.1.2.1]
  omega

theorem transversal (hn : 1 ≤ n) (hc : IsMetric c) (hK : IsKruskal (-c) K)
    {f : Fin (A.common K).count → Label n} (hf : ∀ i, f i ∈ A.pool K i) :
    IsSpanningTree n (univ.image f) ∧ Function.Injective f :=
  (A.merger hn hc hK).transversal hn (by rw [Fintype.card_fin,A.size hn hc hK]) hf
    (fun i => A.pool_off hK _ (hf i))

theorem cheapest_tree (hn : 1 ≤ n) (hc : IsMetric c) (hK : IsKruskal (-c) K) :
    let a := (A.common K).links L hc hK
    IsSpanningTree n (univ.image a.least) ∧ Function.Injective a.least :=
  A.transversal hn hc hK (A.pool_nonempty K)

end TreeFamily
end Reservations.Grid
