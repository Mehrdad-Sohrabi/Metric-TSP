import Reservations.SiteTodayPrice
/-!
# A removable tree attachment at each represented step (§11)

The component reached by a cheap spoke is an actual component after
removing both members. It either has the principal attachment, or
the greedy tree paid for an extra link into it. The mate is never
one of these attachments.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ}
  {D : Finset (Piece n)} {a : Label n} {i : Fin L.m} {V : Piece n}

/-- Lift connectivity of a post-removal component to the original
prefix. This is the arbitrary-component form of pre_reach_C. -/
theorem block_pre (block : L.Block i D) {u v : Fin n}
    (hu : u ∈ D.biUnion id) (hv : v ∈ D.biUnion id) :
    (edgeGraph (L.pre i)).Reachable u v := by
  obtain ⟨A,hA,ha⟩ := mem_biUnion.mp hu
  obtain ⟨B,hB,hb⟩ := mem_biUnion.mp hv
  obtain ⟨W,_,eq⟩ := block
  rw [eq] at hA hB
  have r := (Exposure.mem_component.mp hA).2.symm.trans (Exposure.mem_component.mp hB).2
  let M := edgeGraph (L.pre i)
  have inner {A : Piece n} (h : A ∈ (L.step i).rest) {a b : Fin n} (ha : a ∈ A) (hb : b ∈ A) :
      M.Reachable a b :=
    ((((L.site i).mem_children.mp ((L.avail i).sub ((L.step i).rest_sub h))).1).reach ha hb).mono
      (edgeGraph_mono (L.lower_pre i))
  refine Bands.propagate_reachable r (fun U => ∀ w ∈ U, M.Reachable u w)
    (fun _ h => inner (Exposure.mem_component.mp hA).1 ha h) ?_ v hb
  intro X Y hit run w hw
  obtain ⟨e,he⟩ := run.1.2
  obtain ⟨he,hf⟩ := mem_inter.mp he
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
  have nd := (mem_filter.mp (mem_filter.mp hf).1).2
  have hi : s(a,b) ∈ insideEdges (L.rest i) := by
    refine mem_insideEdges.mpr ⟨nd,?_⟩
    intro y hy
    rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact mem_biUnion.mpr ⟨X,run.2.1,ha⟩
    · exact mem_biUnion.mpr ⟨Y,run.2.2,hb⟩
  have adj : M.Adj a b := edgeGraph_adj.mpr ⟨L.pre_rest hf hi,mt Sym2.mk_isDiag_iff.mpr nd⟩
  exact ((hit a ha).trans adj.reachable).trans (inner run.2.2 hb hw)

variable [NeZero n] {e : Edge L}

theorem Board.stage (B : Board L j) (he : e ∈ B.P.contacts) :
    L.stage (B.label e) = e.1.val + 1 := by
  obtain ⟨hi,hv⟩ := B.P.mem_contacts.mp he
  have source := (B.P.ends _ hi).mem.2
  have cross := B.cuts he
  have hit : B.label e ∈ L.touches e.1 := by
    rcases B.P.ends _ hi with ⟨_,eq⟩|⟨_,eq⟩
    · rw [eq] at cross;exact mem_union_right _ cross
    rw [eq] at cross;exact mem_union_left _ cross
  obtain ⟨u,v,_,cost⟩ := B.point_spec he
  have price := d.band_eq.mpr cost
  have price := price.trans (congrArg d.s (B.level _ hi).symm)
  apply L.stage_live_touch price _ hit
  refine mem_insideEdges.mpr ⟨(mem_filter.mp (cutEdges_subset_edgeFinset'' _ cross)).2,?_⟩
  intro w hw
  rcases Sym2.mem_iff.mp hw with rfl|rfl
  · exact mem_biUnion.mpr ⟨_,(L.step e.1).rest_sub (B.P.sub _ hi hv),u⟩
  exact mem_biUnion.mpr ⟨_,L.ends_live source,v⟩

variable (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)

def touched (J : Finset ℤ) (A : ∀ j, Board L j) (h : ℝ) (i : Fin L.m) (D : Finset (Piece n)) :=
  ∃ j ∈ J, ∃ V ∈ D, (i,V) ∈ (A j).P.contacts ∧ (A j).premium (i,V) < h

def bypass (J : Finset ℤ) (A : ∀ j, Board L j) (h : ℝ) (i : Fin L.m) (a : Label n) :=
  L.stage a = i.val + 1 ∧ ∃ D, L.Block i D ∧ touched J A h i D ∧ a ∈ cutEdges (D.biUnion id)

include hT W in
theorem bypass_exists (member : i ∈ used J A hh) : ∃ a ∈ T, bypass J A h i a := by
  obtain ⟨j,hj,hi⟩ := mem_biUnion.mp member
  obtain ⟨⟨l,V⟩,hv,price,eq⟩ := (used_iff A hh).mp hi
  change l = i at eq
  subst l
  obtain ⟨hs,child⟩ := (A j).P.mem_contacts.mp hv
  obtain ⟨D,block,inD⟩ := L.block_of_child ((A j).P.sub i hs child)
  have touched' : touched J A h i D := ⟨j,hj,V,inD,hv,price⟩
  by_cases same : D = (L.step i).C
  · subst D
    have attach := (Slot.original W i).second
    exact ⟨W.plan.b i,(W.in_tree i).2,(W.second i).1,_,block,touched',
      block.crosses (show L.V i ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _)) attach⟩
  let p := (A j).label (i,V)
  have he := (A j).stage hv
  have reach : p ∈ cutEdges (D.biUnion id) := by
    obtain ⟨first,last,_⟩ := (A j).point_spec hv
    exact mem_cutEdges_pair.mpr (.inl ⟨mem_biUnion.mpr ⟨V,inD,first⟩,
      disjoint_left.mp (block.away ((A j).P.ends _ hs).mem.2) last⟩)
  have bill : p ∈ L.billing (L.topPrice i) i := mem_filter.mpr
    ⟨mem_filter.mpr ⟨cutEdges_subset_edgeFinset'' _ reach,
      (d.band_eq.mp (L.stage_spec he).1.1).2⟩,he⟩
  obtain ⟨a,ha,cut⟩ := block.purchase hT same bill reach
  obtain ⟨old,pay⟩ := mem_inter.mp (mem_filter.mp ha).1
  exact ⟨a,old,(mem_filter.mp pay).2,_,block,touched',cut⟩

theorem bypass_not_mate (bad : bypass J A h i (W.plan.a i)) : False := by
  obtain ⟨_,D,block,_,cross⟩ := bad
  obtain ⟨p,hp,q,hq,eq⟩ := (mem_filter.mp (Slot.original W i).pair).2
  change W.plan.a i = s(p,q) at eq
  rw [eq] at cross
  rcases mem_cutEdges_pair.mp cross with m|m
  · exact disjoint_left.mp block.left hp m.1
  exact disjoint_left.mp block.right hq m.1

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.bypass_exists
#print axioms Reservations.Assembly.Discount.Cutoff.Board.stage
