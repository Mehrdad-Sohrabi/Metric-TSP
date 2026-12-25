import Reservations.SpokeAdvanceOmissions
import Reservations.RouteSides

/-! A tree has at most one label from the two members of a step to any
of its resulting components. In particular the secondary attachments
can be charged injectively to the component increase at that step. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.PriorityRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Bands.Region.Step Bands.Residual Spokes Incidence Incidence.Plan SimpleGraph
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m} {e f : Label n}
  {D : Finset (Piece n)} (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)

include hT in
private theorem unique_edge {U V : Piece n}
    (tree : e ∈ T) (other : f ∈ T)
    (left : ∀ a ∈ U, ∀ b ∈ U, ((edgeGraph T).deleteEdges {e}).Reachable a b)
    (right : ∀ a ∈ V, ∀ b ∈ V, ((edgeGraph T).deleteEdges {e}).Reachable a b)
    (he : e ∈ betweenEdges U V) (hf : f ∈ betweenEdges U V) : e = f := by
  by_contra diff
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp hf).2
  have ac := isAcyclic_edgeGraph_of_isSpanningTree hT.tree
  have hit := edgeGraph_adj.mpr ⟨tree,mt Sym2.mk_isDiag_iff.mpr (hT.tree.1 _ tree)⟩
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ac hit)
  refine ((left _ hu _ ha).trans (Adj.reachable ?_)).trans (right _ hb _ hv)
  exact deleteEdges_adj.mpr ⟨edgeGraph_adj.mpr ⟨other,mt Sym2.mk_isDiag_iff.mpr
    (hT.tree.1 _ other)⟩,fun h => diff (Set.mem_singleton_iff.mp h).symm⟩

include hT in
private theorem before {a b : Fin n} (st : L.stage e = i.val+1)
    (p : (edgeGraph (L.pre i)).Reachable a b) :
    ((edgeGraph T).deleteEdges {e}).Reachable a b := by
  rw [←hT.prefix_reach _ (L.pre_down _)] at p
  refine p.mono ?_
  intro u v adj
  refine deleteEdges_adj.mpr ⟨edgeGraph_mono inter_subset_left adj,?_⟩
  intro eq
  have pre : e ∈ L.pre i := Set.mem_singleton_iff.mp eq ▸ (mem_inter.mp (edgeGraph_adj.mp adj).1).2
  exact (lt_irrefl i) (L.index_pre pre st)

include hT in
private theorem end_before {U : Piece n} (st : L.stage e = i.val+1)
    (cell : d.Cell (L.site i).level U) (a : Fin n) (ha : a ∈ U) (b : Fin n) (hb : b ∈ U) :
    ((edgeGraph T).deleteEdges {e}).Reachable a b :=
  before hT st ((cell.reach ha hb).mono (edgeGraph_mono (L.lower_pre i)))

include hT W in
private theorem one_attachment (tree : e ∈ T) (other : f ∈ T)
    (st : L.stage e = i.val+1) (diff : e ≠ W.plan.a i) (block : L.Block i D)
    (he : e ∈ betweenEdges (L.U i ∪ L.V i) (D.biUnion id))
    (hf : f ∈ betweenEdges (L.U i ∪ L.V i) (D.biUnion id)) : e = f := by
  refine unique_edge hT tree other ?_ (fun _ a _ b => before hT st (block_pre block a b)) he hf
  have a := end_before hT st (L.U_cell i)
  have b := end_before hT st (L.V_cell i)
  obtain ⟨u,hu,v,hv,eq⟩ := (mem_filter.mp (Slot.original W i).pair).2
  change W.plan.a i = s(u,v) at eq
  have link : ((edgeGraph T).deleteEdges {e}).Adj u v := by
    have mate : s(u,v) ∈ T := eq ▸ (W.in_tree i).1
    exact deleteEdges_adj.mpr ⟨edgeGraph_adj.mpr ⟨mate,mt Sym2.mk_isDiag_iff.mpr
      (hT.tree.1 _ mate)⟩,fun h => diff ((Set.mem_singleton_iff.mp h).symm.trans eq.symm)⟩
  intro x hx y hy
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact a x hx y hy
  · exact ((a x hx u hu).trans link.reachable).trans (b v hv y hy)
  · exact ((b x hx v hv).trans link.symm.reachable).trans (a u hu y hy)
  exact b x hx y hy

private theorem include_end {U : Piece n} (hu : U ∈ (L.step i).ends)
    (link : e ∈ betweenEdges U (D.biUnion id)) :
    e ∈ betweenEdges (L.U i ∪ L.V i) (D.biUnion id) := by
  obtain ⟨u,ha,v,hv,rfl⟩ := (mem_filter.mp link).2
  refine mem_betweenEdges_pair.mpr (.inl ⟨?_,hv⟩)
  rcases mem_insert.mp hu with rfl|h
  · exact mem_union_left _ ha
  obtain rfl := mem_singleton.mp h
  exact mem_union_right _ ha

include hT W in
theorem extra_block (tree : e ∈ T) (st : L.stage e = i.val+1)
    (off : e ≠ W.plan.a i) (sec : e ≠ W.plan.b i) :
    ∃ D ∈ (L.step i).sides (L.site i), L.Block i D ∧
      e ∈ betweenEdges (L.U i ∪ L.V i) (D.biUnion id) := by
  have nm : e ∉ betweenEdges (L.U i) (L.V i) := fun he =>
    off (unique_edge hT tree (W.in_tree i).1 (end_before hT st (L.U_cell i))
      (end_before hT st (L.V_cell i)) he (Slot.original W i).pair)
  have bill : e ∈ L.billing (L.topPrice i) i := mem_filter.mpr
    ⟨mem_filter.mpr ⟨subset_edgeFinset_of_isSpanningTree hT.tree tree,
      (d.band_eq.mp (L.stage_spec st).1.1).2⟩,st⟩
  obtain ⟨U,hu,hit⟩ : ∃ U ∈ (L.step i).ends, e ∈ cutEdges U := by
    rcases mem_union.mp (L.stage_spec st).1.2 with left|right
    · exact ⟨_,mem_insert_self ..,left⟩
    exact ⟨_,mem_insert_of_mem (mem_singleton_self _),right⟩
  obtain ⟨D,ok,cross⟩ := L.locate hu (mem_inter.mpr ⟨bill,mem_sdiff.mpr ⟨hit,nm⟩⟩)
  have link := include_end hu cross
  refine ⟨D,side_iff.mpr ⟨?_,?_,U,hu,ok.touch st hu cross⟩,ok,link⟩
  · rintro rfl
    exact sec (one_attachment hT W tree (W.in_tree i).2 st off ok link
      (include_end (mem_insert_of_mem (mem_singleton_self _)) (Slot.original W i).second))
  obtain ⟨V,hv,eq⟩ := ok
  exact mem_image.mpr ⟨V,hv,eq.symm⟩

include hT W in
theorem extra_bound (S : Labels n)
    (valid : ∀ e ∈ S, e ∈ T ∧ L.stage e = i.val+1 ∧ e ≠ W.plan.a i ∧ e ≠ W.plan.b i) :
    S.card ≤ (L.step i).increase (L.site i) := by
  choose! b hb hit using fun e (he : e ∈ S) =>
    extra_block hT W (valid e he).1 (valid e he).2.1 (valid e he).2.2.1 (valid e he).2.2.2
  refine le_trans ?_ (L.avail i).side_count
  apply card_le_card_of_injOn b (fun _ he => hb _ he)
  intro e he f hf eq
  exact one_attachment hT W (valid e he).1 (valid f hf).1 (valid e he).2.1
    (valid e he).2.2.1 (hit _ he).1 (hit _ he).2 (eq.symm ▸ (hit _ hf).2)

end Reservations.Assembly.Discount.Cutoff.PriorityRefund
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.extra_bound

namespace Reservations.Assembly.Discount.Cutoff.PriorityRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 2400000
set_option maxRecDepth 8100
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ}
  (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)

/-- At a represented site the small member has no spokes. Its cut
therefore forces the mate into the completion before any attachment. -/
theorem mate_retained (i : Fin L.m) (j : ℤ) :
    W.plan.a i ∉ total J A hh hT W j := by
  intro gone
  obtain ⟨base,miss⟩ := mem_sdiff.mp gone
  obtain ⟨tree,age,up⟩ := mem_filter.mp base
  have lev := d.strict_price.injective ((L.stage_spec (W.mate i).1).1.1.symm.trans age)
  let D := if (A j).P.B i = L.U i then L.V i else L.U i
  have member : D ∈ (L.step i).ends := by
    unfold D
    split
    · exact mem_insert_of_mem (mem_singleton_self _)
    exact mem_insert_self ..
  have small : D ⊆ L.U i ∪ L.V i := by unfold D; split <;> simp
  have different : (A j).P.B i ≠ D := by
    unfold D
    split
    next eq => rw [eq]; exact (L.avail i).adj.ne
    next ne => exact ne
  have cross : W.plan.a i ∈ cutEdges D := by
    unfold D
    have p : W.plan.a i ∈ betweenEdges (L.U i) (L.V i) := (Slot.original W i).pair
    rw [L.uv] at p
    split
    · exact (mem_inter.mp p).2
    exact (mem_inter.mp p).1
  have avoid {a b : Fin n} (no : s(a,b) ∉ L.touches i) : a ∈ D ↔ b ∈ D := by
    have uncross : s(a,b) ∉ cutEdges D := by
      unfold D
      split
      · exact fun p => no (mem_union_right _ p)
      exact fun p => no (mem_union_left _ p)
    exact ⟨fun x => Classical.byContradiction fun y => uncross (mem_cutEdges_pair.mpr (.inl ⟨x,y⟩)),
      fun y => Classical.byContradiction fun x => uncross (mem_cutEdges_pair.mpr (.inr ⟨y,x⟩))⟩
  obtain ⟨u,hu,v,hv,eq⟩ := mem_cutEdges_iff''.mp cross
  apply mem_compl.mp hv
  have avail : s(u,v) ∈ available L h T (discard J A h) j :=
    eq ▸ (show W.plan.a i ∈ available L h T (discard J A h) j from mem_filter.mpr
      ⟨base,mate_not_discarded W i⟩)
  refine ((complete A hh hT W (discard J A h) j).choose_spec.2.2.2 u v avail (fun x => x ∈ D)
    (fun _ _ p => avoid (L.prefix_avoids ((window d j hh).active lev) p)) ?_ ?_).mp hu
  · intro a ha
    have mem := (mem_filter.mp (((A j).data hh).kruskal.sub ha)).1
    have site := ((A j).P.mem_contacts.mp mem).1
    have src := active_separate (window d j hh) ((A j).level _ site) ((A j).stays _ mem)
      ((window d j hh).active lev)
    have cell : d.Cell j D := lev ▸ ((L.site i).mem_children.mp (L.removal_parent i member)).1
    have ne : (A j).P.B a.1 ≠ D := by
      intro bad
      have id := L.no_repeat ((A j).P.ends _ site).mem.2 (show (A j).P.B a.1 ∈ (L.step i).ends by
        rw [bad];exact member)
      exact different ((congrArg (A j).P.B id.symm).trans bad)
    exact iff_of_false (fun p => disjoint_left.mp src (small p) ((A j).point_spec mem).1)
      (disjoint_left.mp (((A j).end_cell site).separate cell ne) ((A j).point_spec mem).2.1)
  intro a b hk prior
  have ne : s(a,b) ≠ W.plan.a i := fun p => miss (p ▸ hk)
  rw [←eq] at prior
  rcases first W (.inl rfl) ne prior with old|⟨_,mate⟩
  · have allowed := (complete A hh hT W (discard J A h) j).choose_spec.1 hk
    obtain ⟨ht,band,_⟩ := mem_filter.mp (mem_filter.mp allowed).1
    apply avoid
    exact L.pre_avoids (mem_filter.mpr ⟨subset_edgeFinset_of_isSpanningTree hT.tree ht,
      .inr ⟨band.trans (congrArg d.s lev.symm),old⟩⟩) le_rfl rfl
  exact (ne mate.symm).elim

end Reservations.Assembly.Discount.Cutoff.PriorityRefund
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.mate_retained
