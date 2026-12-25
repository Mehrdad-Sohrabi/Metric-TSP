/-
Adapted from [GST26a] (`GSTmetric`), Mehrdad-Sohrabi/Metric-TSP, commit 70eaf8c0, Apache-2.0.
The isolation argument in AttachmentCuts is generalized here from the
principal component to all residual components.
-/
import Reservations.PairPrefix

noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price

set_option maxHeartbeats 1150000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (P : Schedules d hx) {i : Fin P.m} {e : Label n}
  {D E : Finset (Piece n)} {A B : Piece n} {t : ℝ} {T : Labels n}

/-- Components after erasing both ends of a site. -/
def Block (i : Fin P.m) (D : Finset (Piece n)) :=
  ∃ a ∈ (P.step i).rest, D = Exposure.component (P.site i).graph
    ((P.step i).live.erase (P.U i)) (P.V i) a

theorem primary (i : Fin P.m) : P.Block i (P.step i).C := (P.avail i).comp

theorem block_of_child (h : A ∈ (P.step i).rest) : ∃ D, P.Block i D ∧ A ∈ D :=
  ⟨_,⟨A,h,rfl⟩,Exposure.mem_component.mpr ⟨h,.refl _⟩⟩

variable {P}
namespace Block

theorem sub (h : P.Block i D) : D ⊆ (P.step i).rest := by
  obtain ⟨a,_,rfl⟩ := h
  exact fun _ hh => (Exposure.mem_component.mp hh).1

theorem in_rest (h : P.Block i D) : D.biUnion id ⊆ P.rest i := by
  intro v hv
  obtain ⟨W,hw,hv'⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨W,h.sub hw,hv'⟩

theorem closed (h : P.Block i D) (ha : A ∈ D)
    (hb : B ∈ (P.step i).rest) (hab : (P.site i).graph.Adj A B) : B ∈ D := by
  obtain ⟨a,_,rfl⟩ := h
  have hh : (Exposure.remaining (P.site i).graph (P.step i).rest).Adj A B := ⟨hab,
    (Exposure.mem_component.mp ha).1,hb⟩
  exact Exposure.mem_component.mpr ⟨hb,(Exposure.mem_component.mp ha).2.trans hh.reachable⟩

theorem child (h : P.Block i D) (ha : A ∈ D) : A ∈ (P.site i).children :=
  (P.avail i).sub ((P.step i).rest_sub (h.sub ha))

theorem equal (h : P.Block i D) (k : P.Block i E) (ha : A ∈ D) (hb : A ∈ E) : D = E := by
  obtain ⟨a,_,rfl⟩ := h
  obtain ⟨b,_,rfl⟩ := k
  have hr := (Exposure.mem_component.mp ha).2.trans (Exposure.mem_component.mp hb).2.symm
  ext B
  rw [Exposure.mem_component,Exposure.mem_component]
  exact and_congr_right fun _ => ⟨fun u => hr.symm.trans u,fun u => hr.trans u⟩

theorem separate (h : P.Block i D) (k : P.Block i E) (hne : D ≠ E) :
    Disjoint (D.biUnion id) (E.biUnion id) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨A,ha,hv⟩ := mem_biUnion.mp hv
  obtain ⟨B,hb,hw⟩ := mem_biUnion.mp hw
  exact disjoint_left.mp ((P.site i).children_disjoint (h.child ha) (k.child hb)
    (fun he => hne (h.equal k (he ▸ ha) hb))) hv hw

theorem away (h : P.Block i D) (ha : A ∈ (P.step i).ends) :
    Disjoint A (D.biUnion id) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨B,hb,hw⟩ := mem_biUnion.mp hw
  exact disjoint_left.mp ((P.site i).children_disjoint ((P.avail i).sub
    (Region.Step.ends_sub (P.avail i) ha)) (h.child hb)
      (fun e => disjoint_left.mp (P.step i).disjoint_ends (e ▸ ha) (h.sub hb))) hv hw

theorem left (h : P.Block i D) : Disjoint (P.U i) (D.biUnion id) :=
  h.away (mem_insert_self _ _)
theorem right (h : P.Block i D) : Disjoint (P.V i) (D.biUnion id) :=
  h.away (mem_insert_of_mem (mem_singleton_self _))

theorem touch (h : P.Block i D) (hs : P.stage e = i.val+1)
    (ha : A ∈ (P.step i).ends) (he : e ∈ betweenEdges A (D.biUnion id)) :
    ∃ B ∈ D, (P.site i).graph.Adj A B := by
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  obtain ⟨B,hb,hv⟩ := mem_biUnion.mp hv
  refine ⟨B,hb,fun e => disjoint_left.mp (P.step i).disjoint_ends (e ▸ ha) (h.sub hb),
    s(u,v),mem_inter.mpr ⟨mem_betweenEdges_pair.mpr (.inl ⟨hu,hv⟩),
      mem_filter.mpr ⟨(cutEdges_subset_edgeFinset'' A (mem_cutEdges_pair.mpr (.inl ⟨hu,disjoint_left.mp (h.away ha).symm (mem_biUnion.mpr ⟨B,hb,hv⟩)⟩))),(d.band_eq.mp (P.stage_spec hs).1.1).2⟩⟩⟩

theorem isolated (k : P.Block i D) (h : e ∈ P.pre i) : e ∉ cutEdges (D.biUnion id) := by
  intro hh
  have hu := P.pre_upper h
  obtain ⟨u,hu',v,hv',rfl⟩ := mem_cutEdges_iff''.mp hh
  obtain ⟨A,hA,ha⟩ := mem_biUnion.mp hu'
  have hne : u ≠ v := fun he => (mem_compl.mp hv') (he ▸ hu')
  have hP := (P.site i).upper.absorb
    (P.live_sub i (P.rest_sub i (k.in_rest hu'))) (edgeGraph_adj.mpr ⟨hu,hne⟩).reachable
  obtain ⟨B,hB,hb⟩ := (P.site i).children_cover hP
  have hab : A ≠ B := by
    rintro rfl
    exact mem_compl.mp hv' (mem_biUnion.mpr ⟨A,hA,hb⟩)
  have hA' := (P.avail i).sub ((P.step i).rest_sub (k.sub hA))
  have hcut : s(u,v) ∈ cutEdges B := mem_cutEdges_pair.mpr
    (.inr ⟨hb,disjoint_left.mp ((P.site i).children_disjoint hA' hB hab) ha⟩)
  have hnone (j : Fin P.m) (hj : i ≤ j) (he : P.site j = P.site i) :
      B ∉ (P.step j).ends := by
    intro h'
    have hn := P.pre_avoids h hj (congrArg Region.level he.symm)
    rw [Region.Step.ends,mem_insert,mem_singleton] at h'
    rcases h' with rfl | rfl
    · exact hn (mem_union.mpr (.inl hcut))
    · exact hn (mem_union.mpr (.inr hcut))
  have hbl : B ∈ (P.step i).live := by
    by_contra hbl
    obtain ⟨j,hj,he,hj'⟩ := P.absent hB hbl
    exact hnone j hj.le he hj'
  have hrest : B ∈ (P.step i).rest :=
    mem_erase.mpr ⟨fun he => hnone i le_rfl rfl (mem_insert_of_mem (mem_singleton.mpr he)),
      mem_erase.mpr ⟨fun he => hnone i le_rfl rfl (mem_insert.mpr (.inl he)),hbl⟩⟩
  have hadj : (P.site i).graph.Adj A B :=
    ⟨hab,s(u,v),mem_inter.mpr ⟨mem_betweenEdges_pair.mpr (.inl ⟨ha,hb⟩),hu⟩⟩
  exact mem_compl.mp hv' (mem_biUnion.mpr ⟨B,k.closed hA hrest hadj,hb⟩)

/-- Optimality among the orientations and principal components of this
particular unordered pair bounds *both* masses into any common component. -/
theorem cap (k : P.Block i D)
    (hu : ∃ B ∈ D, (P.site i).graph.Adj (P.U i) B)
    (hv : ∃ B ∈ D, (P.site i).graph.Adj (P.V i) B) :
    (∑ f ∈ betweenEdges (P.U i) (D.biUnion id), x f) ≤
      1 + (P.trial i).z + (cutSum x (P.U i) - 2) ∧
    (∑ f ∈ betweenEdges (P.V i) (D.biUnion id), x f) ≤
      1 + (P.trial i).z + (cutSum x (P.V i) - 2) := by
  rw [sum_betweenEdges x k.left,sum_betweenEdges x k.right]
  have ha := P.avail i
  have hrate (A B : Piece n) (t : Region.Step n) (ha : t.Available (P.site i))
      (hl : t.live = (P.step i).live) (he : t.ends = (P.step i).ends)
      (ht : t.trial x = Incidence.attempt x A B (D.biUnion id)) :
      pairSum x A (D.biUnion id) ≤ 1 + (P.trial i).z + (cutSum x A - 2) := by
    have hb : (t.trial x).z ≤ (P.trial i).z := (P.selected i).optimal t hl ha he
    rw [ht] at hb
    simp only [Incidence.Trial.z,Incidence.attempt,Incidence.outsideMass] at hb
    unfold Incidence.Trial.z
    linarith
  constructor
  · exact hrate _ (P.V i) ⟨(P.step i).live,P.U i,P.V i,D⟩
      ⟨ha.sub,ha.left,ha.right,ha.adj,k,hu,hv⟩ rfl rfl rfl
  · have hs : ∃ a ∈ ((P.step i).live.erase (P.V i)).erase (P.U i),
        D = Exposure.component (P.site i).graph ((P.step i).live.erase (P.V i)) (P.U i) a := by
      unfold Exposure.component
      rw [erase_right_comm]
      exact k
    refine hrate _ (P.U i) ⟨(P.step i).live,P.V i,P.U i,D⟩
      ⟨ha.sub,ha.right,ha.left,ha.adj.symm,hs,hv,hu⟩ rfl ?_ rfl
    exact pair_comm _ _

theorem crosses (k : P.Block i D)
    (ha : A ∈ (P.step i).ends) (he : e ∈ betweenEdges A (D.biUnion id)) :
    e ∈ cutEdges (D.biUnion id) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  exact mem_cutEdges_pair.mpr (.inr ⟨hv,disjoint_left.mp (k.away ha) hu⟩)

theorem meets (k : P.Block i D) (hs : P.stage e = i.val+1)
    (he : e ∈ cutEdges (D.biUnion id)) :
    ∃ A ∈ (P.step i).ends, e ∈ betweenEdges A (D.biUnion id) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp he
  have hh := (P.stage_spec hs).1.2
  rcases mem_union.mp hh with h | h
  · refine ⟨P.U i,mem_insert_self _ _,mem_betweenEdges_pair.mpr (.inr ⟨?_,hu⟩)⟩
    exact ((mem_cutEdges_pair.mp h).resolve_left
      (fun h => disjoint_left.mp k.left h.1 hu)).1
  · refine ⟨P.V i,mem_insert_of_mem (mem_singleton_self _),mem_betweenEdges_pair.mpr (.inr ⟨?_,hu⟩)⟩
    exact ((mem_cutEdges_pair.mp h).resolve_left
      (fun h => disjoint_left.mp k.right h.1 hu)).1

theorem unique (k : P.Block i D) (g : P.Block i E) (hs : P.stage e = i.val+1)
    (he : e ∈ cutEdges (D.biUnion id)) (hf : e ∈ cutEdges (E.biUnion id)) : D = E := by
  obtain ⟨A,ha,h⟩ := k.meets hs he
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp h).2
  rcases mem_cutEdges_pair.mp hf with h'|h'
  · exact (disjoint_left.mp (g.away ha) hu h'.1).elim
  · exact by_contra fun h => disjoint_left.mp (k.separate g h) hv h'.1

theorem last_class (k : P.Block i D) (hne : D ≠ (P.step i).C) (hs : P.stage e = i.val+1)
    (he : e ∈ cutEdges (D.biUnion id)) : P.kind e = 2 := by
  have h0 : e ∉ betweenEdges (P.U i) (P.V i) := by
    intro h
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp h).2
    exact (mem_cutEdges_pair.mp he).elim (fun h' => disjoint_left.mp k.left hu h'.1)
      (fun h' => disjoint_left.mp k.right hv h'.1)
  have h1 : e ∉ betweenEdges (P.V i) (P.C i) :=
    fun h => hne (k.unique (P.primary i) hs he ((P.primary i).crosses
      (mem_insert_of_mem (mem_singleton_self _)) h))
  rw [(P.stage_spec hs).2,kindAt,ite_eq_right h0,ite_eq_right h1]

end Block

end Reservations.Bands.Schedules
