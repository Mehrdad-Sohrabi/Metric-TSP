import RecursiveTSP.GridRegions
import RecursiveTSP.RegionBudget

/-!
# The actual exterior candidates on the price grid

The nonarticulation condition is expressed before contracting each
child. The graph of cheap links on the complement of U inside P must
connect that complement. Connectivity inside U comes from its lower
cell. These two conditions give every exchange needed for a proposal.
-/
noncomputable section
namespace RecursiveTSP.Price.Grid.Region
open TSPGap Finset Classical
open RecursiveTSP.RegionScore
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} (R : Region d)
variable {U V S : Shore n} {r : RootEdge n} {μ : TreeDist n (r.restrict x)}

def remaining (U : Shore n) :=
  (d.F (R.level+1)).filter (Repairs.internal (R.P \ U))

def nonarticulation (U : Shore n) : Prop :=
  ∀ u ∈ R.P \ U, ∀ v ∈ R.P \ U, (edgeGraph (R.remaining U)).Reachable u v

def candidates : Finset (Shore n) :=
  R.children.filter fun U => R.nonarticulation U ∧ cutSum x U ≤ 2.2 ∧ pairSum x U R.Pᶜ ≤ 0.8

theorem mem_candidates : U ∈ R.candidates ↔
    U ∈ R.children ∧ R.nonarticulation U ∧ cutSum x U ≤ 2.2 ∧ pairSum x U R.Pᶜ ≤ 0.8 :=
  mem_filter

private theorem find_boundary (hs : ¬NoSplit V S) :
    ∃ u ∈ V, ∃ v ∈ V, u ∈ S ∧ v ∉ S := by
  by_contra hn
  apply hs
  intro u hu v hv
  exact ⟨fun h => by_contra (fun hh => hn ⟨u,hu,v,hv,h,hh⟩),
    fun h => by_contra (fun hh => hn ⟨v,hv,u,hu,h,hh⟩)⟩

theorem cheap_edges (ha : U ∈ R.candidates) (hs : ¬(NoSplit U S ∧ NoSplit (R.P \ U) S)) :
    ∃ e ∈ cutEdges S, Repairs.internal R.P e ∧ e ∉ cutEdges U ∧ c e ≤ 1.0046 * d.s R.level := by
  obtain ⟨hc,hna,-,-⟩ := R.mem_candidates.mp ha
  obtain ⟨hu,hp⟩ := R.mem_children.mp hc
  by_cases hin : NoSplit U S
  · obtain ⟨u,ha,v,hb,h1,h2⟩ := find_boundary (fun h => hs ⟨hin,h⟩)
    obtain ⟨p⟩ := hna u ha v hb
    obtain ⟨a,-,hf,ht⟩ := p.exists_boundary_dart {w | w ∈ S} h1 h2
    have hm := mem_filter.mp (edgeGraph_adj.mp a.adj).1
    refine ⟨_,mem_cutEdges_iff''.mpr ⟨_,hf,_,mem_compl.mpr ht,rfl⟩,
      fun w hw => (mem_sdiff.mp (hm.2 w hw)).1,?_,?_⟩
    · exact Repairs.miss_internal hm.2 (fun _ h _ h' =>
        iff_of_false (mem_sdiff.mp h).2 (mem_sdiff.mp h').2)
    · rw [← d.succ]
      exact (mem_filter.mp hm.1).2.le
  · obtain ⟨u,ha,v,hb,h1,h2⟩ := find_boundary hin
    obtain ⟨p⟩ := hu.reach ha hb
    obtain ⟨a,-,hf,ht⟩ := p.exists_boundary_dart {w | w ∈ S ∧ w ∈ U}
      (show u ∈ {w | w ∈ S ∧ w ∈ U} from ⟨h1,ha⟩) (fun h => h2 h.1)
    have hdst := hu.absorb hf.2 a.adj.reachable
    have he : Repairs.internal U s(a.fst,a.snd) := by
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hf.2
      · exact hdst
    refine ⟨s(a.fst,a.snd),mem_cutEdges_iff''.mpr
      ⟨_,hf.1,_,mem_compl.mpr (fun h => ht ⟨h,hdst⟩),rfl⟩,
      fun w hw => hp (he w hw),Repairs.miss_internal he (fun _ h _ h' => iff_of_true h h'),?_⟩
    rw [← d.succ]
    exact (mem_filter.mp (d.F_mono (show R.level ≤ R.level+1 by omega)
      (edgeGraph_adj.mp a.adj).1)).2.le

theorem avoids (hr : r.u₀ ∉ R.P) (hc : c r.edge = 0) : AvoidsRootEdge r R.P := by
  refine ⟨hr,?_⟩
  intro hv
  have hedge : r.edge ∈ d.F (R.level+1) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [hc]; exact d.positive _⟩
    simpa [RootEdge.edge] using r.ne
  have hadj : (edgeGraph (d.F (R.level+1))).Adj r.u₀ r.v₀ :=
    edgeGraph_adj.mpr ⟨hedge,r.ne⟩
  exact hr (R.upper.absorb hv hadj.symm.reachable)

theorem restrict_cut (hr : r.u₀ ∉ R.P) (hc : c r.edge = 0) :
    cutSum (r.restrict x) R.P = cutSum x R.P := cutSum_restrict (R.avoids hr hc)

theorem outer_agree (hr : r.u₀ ∉ R.P) (hc : c r.edge = 0) (hu : U ⊆ R.P) :
    pairSum (r.restrict x) U R.Pᶜ = pairSum x U R.Pᶜ := by
  have hd : Disjoint U R.Pᶜ := disjoint_left.mpr fun _ h h' => mem_compl.mp h' (hu h)
  rw [← sum_betweenEdges _ hd,← sum_betweenEdges _ hd]
  exact RootEdge.sum_restrict_of_notMem (fun h =>
    r.edge_notMem_cutEdges (R.avoids hr hc) (RegionScore.outer_cut hu h))

def proposalRegion (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ)
    (hr : r.u₀ ∉ R.P) (hc : c r.edge = 0) (he : cutSum x R.P - 2 < 2) :
    ProposalRegion c x (r.restrict x) μ d.fullTree := by
  let e := (Fintype.equivFin (↥R.candidates)).symm
  let C := fun i => (e i).val
  have hm (i) : C i ∈ R.candidates := (e i).property
  have hchild (i) := R.child_of_mem (R.mem_candidates.mp (hm i)).1
  have ha := R.avoids hr hc
  refine {
    P := R.P
    s := d.s R.level
    m := Fintype.card (↥R.candidates)
    U := C
    test := tested_of_restriction (restrict_isRestrictedLP hx) hμ R.upper.nonempty ha
      (by rw [cutSum_restrict ha]; linarith)
    hs := (d.positive R.level).le
    child := hchild
    eligible := ?_
    apart := ?_
    agree := fun i => R.outer_agree hr hc (hchild i).lt.1
    low := ?_
    available := fun i _ h => R.cheap_edges (hm i) h
  }
  · intro i
    obtain ⟨_,_,hl,hu⟩ := R.mem_candidates.mp (hm i)
    have hs := (hchild i).lt.1
    exact ⟨hs,by rwa [cutSum_restrict (ha.mono hs)], by rwa [R.outer_agree hr hc hs]⟩
  · intro i j h
    exact R.children_disjoint (R.mem_candidates.mp (hm i)).1 (R.mem_candidates.mp (hm j)).1
      (fun heq => h (e.injective (Subtype.ext heq)))
  · intro i f hf _
    have hcell := (R.mem_children.mp (R.mem_candidates.mp (hm i)).1).1
    exact hcell.price disjoint_compl_right (B := (C i)ᶜ)
      (mem_filter.mpr ⟨mem_univ _,mem_cutEdges_iff''.mp hf⟩)

theorem proposal_A (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ)
    (hr : r.u₀ ∉ R.P) (hc : c r.edge = 0) (he : cutSum x R.P - 2 < 2) :
    (R.proposalRegion hx hμ hr hc he).A =
      ∑ U ∈ R.candidates, min (pairSum x U R.Pᶜ) 0.013 := by
  let e := (Fintype.equivFin (↥R.candidates)).symm
  rw [sum_subtype R.candidates (p := fun U => U ∈ R.candidates) (fun _ => Iff.rfl)]
  exact e.sum_comp (fun U => min (pairSum x U.val R.Pᶜ) 0.013)

end RecursiveTSP.Price.Grid.Region
