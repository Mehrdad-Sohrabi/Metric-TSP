import Shift.BidTime

/-!
# Correctness of the three computed links

The tree and the computed minimum labels agree on each site, even in
the presence of ties. All stage and minimum-cost comparisons refer to
the ordered plan in the parent proof.
-/
namespace Reservations.ShiftMachine
open MetricTSP TSPGap Finset Bands

variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
  {hx : x ∈ TSPGap.subtourLP n} {P : Schedules d hx} {es : Edges}
  {T : Prim.Links n} {i : Fin P.m} {r : Event}

lemma tree_link (hc : Metric c) (hr : Represents es T.val) {A B : Reservations.Piece n}
    {U V : Node} (hu : decode n U = A) (hv : decode n V = B)
    (ha : A ⊆ P.live i) (hb : B ⊆ P.live i)
    (hA : d.Cell (P.site i).level A) (hd : Disjoint A B)
    (ht : ∀ f ∈ cutEdges A, f ∈ P.touches i)
    (k : ℕ) (hk : ∀ {e}, P.stage e = i.val+1 →
      (P.kind e = k ↔ e ∈ betweenEdges A B))
    (he : ∃ e ∈ T, P.stage e = i.val+1 ∧ P.kind e = k ∧
      ∀ f, P.stage f = i.val+1 → P.kind f = k → realCost c e ≤ realCost c f) :
    ∃ e ∈ T, P.stage e = i.val+1 ∧ P.kind e = k ∧
      (∀ f, P.stage f = i.val+1 → P.kind f = k → realCost c e ≤ realCost c f) ∧
      Names (cheapest (input c) (es,U,V)) e := by
  obtain ⟨e,he,hs,he',hmin⟩ := he
  have hl := (hk hs).mp he'
  have hh := cheapest_spec hc (names_tree hr) U V
    ⟨e,he,by rw [hu,hv]; exact hl⟩
  rw [hu,hv] at hh
  obtain ⟨f,hf,hf',hname,hcheap⟩ := hh
  have hc' := hcheap _ he hl
  have hcut : f ∈ cutEdges A := by
    obtain ⟨u,hu',v,hv',rfl⟩ := (mem_filter.mp hf').2
    exact mem_cutEdges_pair.mpr (.inl ⟨hu',disjoint_left.mp hd.symm hv'⟩)
  have hp := (d.band_eq.mp (P.stage_spec hs).1.1).2
  have hfs := P.stage_witness ha hb (hA.price hd hf')
    (mem_filter.mpr ⟨cutEdges_subset_edgeFinset'' _ hcut,hc'.trans_lt hp⟩) hf' (ht f hcut)
  exact ⟨f,hf,hfs,(hk hfs).mpr hf',fun g hg hg' => hc'.trans (hmin g hg hg'),hname⟩

lemma mate_link (hc : Metric c) (hr : Represents es T.val) (hT : Greedy P.priorityKey T)
    (match' : Match P r i) :
    ∃ e ∈ T, P.stage e = i.val+1 ∧ P.kind e = 0 ∧
      (∀ f, P.stage f = i.val+1 → P.kind f = 0 → realCost c e ≤ realCost c f) ∧
      Names (attachments (input c) es r).1 e := by
  have hu : decode n r.2.2.1.1 = P.U i := congrArg Bands.Region.Step.U match'.2
  have hv : decode n r.2.2.1.2 = P.V i := congrArg Bands.Region.Step.V match'.2
  exact tree_link hc hr hu hv (P.U_live i) (P.V_live i) (P.U_cell i)
    (Region.Step.disjoint_uv (P.avail i)) (fun _ h => mem_union.mpr (.inl h))
    0 (fun hs => P.kind_zero hs) (P.get_mate hT i)

lemma principal_eq (match' : Match P r i) : decode n r.2.2.2.flatten = P.C i := by
  rw [decode_flatten]
  exact congrArg (fun z : Bands.Region.Step n => z.C.biUnion id) match'.2

lemma second_link (hc : Metric c) (hr : Represents es T.val) (hT : Greedy P.priorityKey T)
    (match' : Match P r i) :
    ∃ e ∈ T, P.stage e = i.val+1 ∧ P.kind e = 1 ∧
      (∀ f, P.stage f = i.val+1 → P.kind f = 1 → realCost c e ≤ realCost c f) ∧
      Names (attachments (input c) es r).2.1 e := by
  have hv : decode n r.2.2.1.2 = P.V i := congrArg Bands.Region.Step.V match'.2
  exact tree_link hc hr hv (principal_eq match') (P.V_live i)
    ((P.C_sub i).trans (P.rest_sub i)) (P.V_cell i)
    (P.avail i).rightC (fun _ h => mem_union.mpr (.inr h))
    1 (fun hs => P.kind_one hs) (P.get_attachment hT i)

lemma repair_link (hc : Metric c) (es : Edges) (match' : Match P r i) :
    ∃ e ∈ betweenEdges (P.U i) (P.C i), realCost c e < d.s ((P.site i).level+1) ∧
      (∀ f ∈ betweenEdges (P.U i) (P.C i), realCost c e ≤ realCost c f) ∧
      Names (attachments (input c) es r).2.2 e := by
  have hu : decode n r.2.2.1.1 = P.U i := congrArg Bands.Region.Step.U match'.2
  have hv := principal_eq match'
  obtain ⟨g,hg,hg',_⟩ := P.get_repair i
  have hh := cheapest_spec hc (names_all n) r.2.2.1.1 r.2.2.2.flatten
    ⟨g,mem_univ _,by rw [hu,hv]; exact hg⟩
  rw [hu,hv] at hh
  obtain ⟨f,_,hf,hname,hcheap⟩ := hh
  refine ⟨f,hf,(hcheap g (mem_univ _) hg).trans_lt hg',fun e => hcheap e (mem_univ _),?_⟩
  dsimp only [attachments]
  rw [normalize_input,Prim.cities_correct]
  exact hname

end Reservations.ShiftMachine
