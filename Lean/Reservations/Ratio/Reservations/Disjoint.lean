import Reservations.Edits

/-!
# Simultaneous reservation across disjoint exterior regions

Edits are specified as multisets. For a region we delete L, add a repair
multiset A, and distinguish one reserved edge. Connectivity of each edited
interior suffices irrespective of all exterior links. No label is assumed
unique in the original sample.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {ι : Type} {c x : Vec n} {G H : Edges n}
    {D : Finset ι} {P U : ι → Shore n}

theorem replace_many (hg : (RecursiveTSP.Pricing.support G).Connected)
    (hs : ∀ i ∈ D, Spans H (P i))
    (keep : ∀ e ∈ G, e ∈ H ∨ ∃ i ∈ D, e ∈ internalEdges (P i)) :
    (RecursiveTSP.Pricing.support H).Connected := by
  let _ := hg.nonempty
  have edge (a b : Fin n) (h : (RecursiveTSP.Pricing.support G).Adj a b) :
      (RecursiveTSP.Pricing.support H).Reachable a b := by
    rcases keep _ h.1 with hH|⟨i,hi,he⟩
    · exact (show (RecursiveTSP.Pricing.support H).Adj a b from ⟨hH,h.ne⟩).reachable
    · obtain ⟨_,ha,hb⟩ := mem_internalEdges_pair.mp he
      exact (hs i hi a ha b hb).mono (by
        intro u v huv
        exact ⟨huv.1.1,huv.ne⟩)
  refine ⟨?_⟩
  intro a b
  obtain ⟨p⟩ := hg.preconnected a b
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih => exact (edge _ _ h).trans ih

theorem no_exit (hu : ∀ i ∈ D, U i ⊆ P i)
    (sep : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (P i) (P j))
    {i : ι} (hi : i ∈ D) {j : ι} (hj : j ∈ D)
    {e : Label n} (he : e ∈ internalEdges (P j)) : e ∉ outer (P i) (U i) := by
  rw [outer_eq (hu i hi)]
  by_cases h : i = j
  · subst j; exact fun hv => (mem_sdiff.mp hv).2 he
  · have dis : Disjoint (P j) (U i) := (sep i hi j hj h).symm.mono_right (hu i hi)
    exact fun hv => side_no_cross (.inr dis) he (mem_sdiff.mp hv).1

theorem copies_add (A : ι → Edges n) (e : ι → Label n) (D : Finset ι) :
    (∑ i ∈ D, (A i + ({e i} : Edges n))) = (∑ i ∈ D, A i) + copies D e := by
  have eq : (∑ i ∈ D, ({e i} : Edges n)) = copies D e := by
    induction D using Finset.induction_on with
    | empty => simp [copies]
    | @insert i s hi ih =>
      rw [sum_insert hi,ih]
      simp [copies,insert_val_of_notMem hi]
  rw [sum_add_distrib,eq]

structure Edits (G : Edges n) (D : Finset ι) (P U : ι → Shore n)
    (L A : ι → Edges n) (e : ι → Label n) : Prop where
  sub : ∀ i ∈ D, L i ≤ G
  child : ∀ i ∈ D, U i ⊆ P i
  apart : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (P i) (P j)
  rem : ∀ i ∈ D, ∀ f ∈ L i, f ∈ inner (P i) (U i)
  free : ∀ i ∈ D, ∀ f ∈ G - L i, f ∉ inner (P i) (U i)
  repair : ∀ i ∈ D, ∀ f ∈ A i, f ∈ internalEdges (P i) ∧ f ∉ inner (P i) (U i)
  edge : ∀ i ∈ D, e i ∈ inner (P i) (U i)
  spans : ∀ i ∈ D, Spans (((G-L i).filter (fun f => f ∈ internalEdges (P i))) + A i + {e i}) (P i)
  odd : ∀ i ∈ D, Odd (count G (outer (P i) (U i)))

variable {L A : ι → Edges n} {e : ι → Label n}

def edited (G : Edges n) (D : Finset ι) (L A : ι → Edges n) :=
  G - (∑ i ∈ D, L i) + (∑ i ∈ D, A i)

theorem Edits.total (m : Edits G D P U L A e) : (∑ i ∈ D, L i) ≤ G := by
  refine sub_many D L m.sub fun i hi j hj hne f hf hg => ?_
  exact disjoint_left.mp (disjoint_internalEdges (m.apart i hi j hj hne))
    (mem_inter.mp (m.rem i hi f hf)).2 (mem_inter.mp (m.rem j hj f hg)).2

theorem Edits.localSpan (m : Edits G D P U L A e) (i) (hi : i ∈ D) :
    Spans (edited G D L A + copies D e) (P i) := by
  intro a ha b hb
  apply (m.spans i hi a ha b hb).mono
  intro u v h
  refine ⟨⟨?_,h.1.2⟩,h.ne⟩
  have inside : s(u,v) ∈ internalEdges (P i) := h.1.2
  have he := h.1.1
  simp only [Multiset.mem_add,Multiset.mem_singleton] at he
  simp only [edited,Multiset.mem_add]
  rcases he with (hF|hA)|hE
  · refine .inl (.inl (preserve D L m.total hi (Multiset.mem_filter.mp hF).1 ?_))
    intro j hj ne hj'
    exact disjoint_left.mp (disjoint_internalEdges (m.apart i hi j hj ne.symm)) inside
      (mem_inter.mp (m.rem j hj _ hj')).2
  · exact .inl (.inr ((mem_some D A).mpr ⟨i,hi,hA⟩))
  · exact .inr (mem_copies.mpr ⟨i,hi,hE.symm⟩)

theorem Edits.exit_count (m : Edits G D P U L A e) (i) (hi : i ∈ D) :
    count (edited G D L A) (outer (P i) (U i)) = count G (outer (P i) (U i)) := by
  let O := outer (P i) (U i)
  have hL : count (∑ j ∈ D, L j) O = 0 := by
    apply count_zero
    intro f hf
    obtain ⟨j,hj,hf⟩ := (mem_some D L).mp hf
    exact no_exit m.child m.apart hi hj (mem_inter.mp (m.rem j hj _ hf)).2
  have hA : count (∑ j ∈ D, A j) O = 0 := by
    apply count_zero
    intro f hf
    obtain ⟨j,hj,hf⟩ := (mem_some D A).mp hf
    exact no_exit m.child m.apart hi hj (m.repair j hj _ hf).1
  have eq := congrArg (fun H => count H O) (Multiset.sub_add_cancel m.total)
  simp only [count_add,hL,add_zero] at eq
  exact (count_add _ _ O).trans (by rw [hA,add_zero]; exact eq)

theorem Edits.ready (m : Edits G D P U L A e) (hg : (RecursiveTSP.Pricing.support G).Connected)
    (hl : ∀ f ∈ G, ¬ f.IsDiag) : Ready (edited G D L A) D P U e := by
  refine ⟨⟨m.child,fun i hi j hj h => .inl (m.apart i hi j hj h)⟩,
    ?_,?_,m.localSpan,m.edge,?_,?_⟩
  · intro f hf
    rcases Multiset.mem_add.mp hf with h|h
    · exact hl f (Multiset.mem_of_le (Multiset.sub_le_self _ _) h)
    · obtain ⟨j,hj,hf⟩ := (mem_some D A).mp h
      exact (mem_internalEdges.mp (m.repair _ hj _ hf).1).1
  · refine replace_many hg m.localSpan fun f hf => ?_
    have hf' : f ∈ G - (∑ i ∈ D, L i) + (∑ i ∈ D, L i) := by
      rw [Multiset.sub_add_cancel m.total]
      exact hf
    rcases Multiset.mem_add.mp hf' with h|h
    · exact .inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h))))
    · obtain ⟨j,hj,hf⟩ := (mem_some D L).mp h
      exact .inr ⟨j,hj,(mem_inter.mp (m.rem _ hj _ hf)).2⟩
  · intro i hi f hf
    rcases Multiset.mem_add.mp hf with h|h
    · have sub : G - (∑ j ∈ D, L j) ≤ G - L i := by
        apply Multiset.le_iff_count.mpr
        intro u
        rw [Multiset.count_sub,Multiset.count_sub,count_many]
        exact Nat.sub_le_sub_left (single_le_sum (f := fun i => Multiset.count u (L i))
          (fun _ _ => Nat.zero_le _) hi) _
      exact m.free i hi f (Multiset.mem_of_le sub h)
    · obtain ⟨j,hj,hf⟩ := (mem_some D A).mp h
      by_cases hij : i = j
      · subst j; exact (m.repair _ hi _ hf).2
      · exact fun hin => disjoint_left.mp (disjoint_internalEdges (m.apart i hi j hj hij))
          (mem_inter.mp hin).2 (m.repair _ hj _ hf).1
  · intro i hi
    change Odd (count (edited G D L A) _)
    rw [m.exit_count i hi]
    exact m.odd i hi

theorem Edits.tour (m : Edits G D P U L A e)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hg : (RecursiveTSP.Pricing.support G).Connected)
    (hl : ∀ f ∈ G, ¬ f.IsDiag) (credit : ι → ℝ)
    (paid : ∀ i ∈ D, cost c (A i + {e i}) + credit i ≤
        cost c (L i) + c (e i) * (1 - pairSum x (U i) (P i)ᶜ)) :
    TourAt c (cost c G + lpCost c x / 2 - ∑ i ∈ D, credit i) := by
  have h := (m.ready hg hl).tour hn hc hx
  obtain ⟨v,W,hw,hc'⟩ := h
  have eq : cost c (edited G D L A + copies D e) =
      cost c (G - ∑ i ∈ D, L i) + ∑ i ∈ D, cost c (A i + {e i}) := by
    unfold edited
    rw [add_assoc,← copies_add,cost_add,cost_sum]
  have old := congrArg (cost c) (Multiset.sub_add_cancel m.total)
  rw [cost_add,cost_sum] at old
  have total := sum_le_sum paid
  rw [sum_add_distrib,sum_add_distrib] at total
  rw [eq] at hc'
  exact ⟨v,W,hw,by linarith only [old,total,hc']⟩

end Reservations.Exterior.Exchange
