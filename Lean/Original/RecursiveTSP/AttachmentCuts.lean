import RecursiveTSP.RankTree
import RecursiveTSP.Contraction

/-!
# The lower prefixes isolate all three pieces

At a scheduled site the two endpoints and the designated component are
already connected internally, and none has an earlier edge leaving it.
These cut facts let Kruskal force the two required links.
-/

noncomputable section
namespace RecursiveTSP.Price.Grid.Schedules

open TSPGap Finset Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {hx : x ∈ subtourLP n}
  (P : Schedules d hx) {i j : Fin P.m} {f e : Sym2 (Fin n)}

/-- All earlier labels, including residual links of this price interval. -/
def pre (i : Fin P.m) : Labels n := (edgeFinset n).filter fun e =>
  d.band e < d.s (P.site i).level ∨
  d.band e = d.s (P.site i).level ∧ P.stage e ≤ i.val

theorem pre_down (i : Fin P.m) : Down P.priorityKey (P.pre i) := by
  refine ⟨filter_subset _ _, fun e he f hf h => mem_filter.mpr ⟨hf,?_⟩⟩
  rcases P.priority_le.mp h with hb | ⟨hb,hs⟩
  · exact .inl (hb.trans_le ((mem_filter.mp he).2.elim (fun h => h.le) (fun h => h.1.le)))
  · rw [hb]
    exact (mem_filter.mp he).2.imp_right fun h => ⟨h.1,
      (hs.elim (fun hh => hh.le) (fun hh => hh.1.le)).trans h.2⟩

theorem lower_pre (i : Fin P.m) : d.F (P.site i).level ⊆ P.pre i :=
  fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,.inl (d.band_lt.mpr (mem_filter.mp h).2)⟩

theorem pre_upper (h : e ∈ P.pre i) : e ∈ d.F ((P.site i).level+1) := by
  refine mem_filter.mpr ⟨(mem_filter.mp h).1,d.band_lt.mp ?_⟩
  exact ((mem_filter.mp h).2.elim (fun h => h.le) (fun h => h.1.le)).trans_lt
    (d.strict_price (by omega))

theorem pre_avoids (h : e ∈ P.pre i) (hj : i ≤ j)
    (he : (P.site i).level = (P.site j).level) : e ∉ P.touches j := by
  rcases (mem_filter.mp h).2 with hb | ⟨hb,hs⟩ <;> rw [he] at hb
  · exact fun hh => (mem_union.mp hh).elim ((P.U_cell j).no_cut hb) ((P.V_cell j).no_cut hb)
  · intro hh
    have hlt := P.stage_hit (mem_filter.mpr ⟨mem_univ j,hb,hh⟩)
    omega

theorem pre_avoids_C (h : e ∈ P.pre i) : e ∉ cutEdges (P.C i) := by
  intro hh
  have hu := P.pre_upper h
  obtain ⟨u,hu',v,hv',rfl⟩ := mem_cutEdges_iff''.mp hh
  obtain ⟨A,hA,ha⟩ := mem_biUnion.mp hu'
  have hne : u ≠ v := fun he => (mem_compl.mp hv') (he ▸ hu')
  have hP := (P.site i).upper.absorb
    (P.live_sub i (P.rest_sub i (P.C_sub i hu'))) (edgeGraph_adj.mpr ⟨hu,hne⟩).reachable
  obtain ⟨B,hB,hb⟩ := (P.site i).children_cover hP
  have hab : A ≠ B := by
    rintro rfl
    exact mem_compl.mp hv' (mem_biUnion.mpr ⟨A,hA,hb⟩)
  have hA' := (P.avail i).sub ((P.step i).rest_sub ((P.avail i).C_sub hA))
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
  exact mem_compl.mp hv' (mem_biUnion.mpr ⟨B,(P.avail i).comp_closed hA hrest hadj,hb⟩)

theorem pre_avoids_pair (h : e ∈ P.pre i) : e ∉ cutEdges (P.U i ∪ P.V i) := by
  have hn := P.pre_avoids h le_rfl rfl
  intro hh
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp hh
  have hv' := mem_compl.mp hv
  rcases mem_union.mp hu with hu | hu
  · exact hn (mem_union.mpr (.inl
      (mem_cutEdges_pair.mpr (.inl ⟨hu,fun h => hv' (mem_union.mpr (.inl h))⟩))))
  · exact hn (mem_union.mpr (.inr
      (mem_cutEdges_pair.mpr (.inl ⟨hu,fun h => hv' (mem_union.mpr (.inr h))⟩))))

theorem pre_rest (he : e ∈ d.F ((P.site i).level+1))
    (hh : e ∈ insideEdges (P.rest i)) : e ∈ P.pre i := by
  refine mem_filter.mpr ⟨(mem_filter.mp he).1,?_⟩
  rcases lt_or_ge (c e) (d.s (P.site i).level) with h | h
  · exact .inl (d.band_lt.mpr h)
  have hb := d.band_eq.mpr ⟨h,(mem_filter.mp he).2⟩
  refine .inr ⟨hb,?_⟩
  have hm := mem_insideEdges.mp hh
  have hs := P.stage_live hb (mem_insideEdges.mpr
    ⟨hm.1,fun v hv => P.rest_sub i (hm.2 v hv)⟩)
  by_contra! h'
  obtain ⟨⟨-,ht⟩,-⟩ := P.stage_spec (show P.stage e = i.val+1 by omega)
  have aux {A : Shore n} (ha : A ∈ (P.step i).ends) : e ∉ cutEdges A := by
    intro hcut
    obtain ⟨u,hu,v,_,rfl⟩ := mem_cutEdges_iff''.mp hcut
    obtain ⟨B,hB,hb⟩ := mem_biUnion.mp (hm.2 u (Sym2.mem_iff.mpr (.inl rfl)))
    have hne : A ≠ B := fun eq => disjoint_left.mp (P.step i).disjoint_ends ha (eq.symm ▸ hB)
    exact disjoint_left.mp ((P.site i).children_disjoint
      ((P.avail i).sub (Region.Step.ends_sub (P.avail i) ha))
      ((P.avail i).sub ((P.step i).rest_sub hB)) hne) hu hb
  exact (mem_union.mp ht).elim (aux (mem_insert_self _ _))
    (aux (mem_insert_of_mem (mem_singleton_self _)))

theorem pre_reach_C {u v : Fin n} (hu : u ∈ P.C i) (hv : v ∈ P.C i) :
    (edgeGraph (P.pre i)).Reachable u v := by
  obtain ⟨A,hA,ha⟩ := mem_biUnion.mp hu
  obtain ⟨B,hB,hb⟩ := mem_biUnion.mp hv
  obtain ⟨W,_,he⟩ := (P.avail i).comp
  rw [he] at hA hB
  have hr := (Exposure.mem_component.mp hA).2.symm.trans (Exposure.mem_component.mp hB).2
  let M := edgeGraph (P.pre i)
  have inner {A : Shore n} (h : A ∈ (P.step i).rest) {a b : Fin n} (ha : a ∈ A) (hb : b ∈ A) :
      M.Reachable a b :=
    ((((P.site i).mem_children.mp ((P.avail i).sub ((P.step i).rest_sub h))).1).reach ha hb).mono
      (edgeGraph_mono (P.lower_pre i))
  refine propagate_reachable hr (fun D => ∀ w ∈ D, M.Reachable u w)
    (fun _ h => inner (Exposure.mem_component.mp hA).1 ha h) ?_ v hb
  intro X Y hXY hX w hw
  obtain ⟨e,he⟩ := hX.1.2
  obtain ⟨he,hf⟩ := mem_inter.mp he
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
  have hnd := (mem_filter.mp (mem_filter.mp hf).1).2
  have hi : s(a,b) ∈ insideEdges (P.rest i) := by
    refine mem_insideEdges.mpr ⟨hnd,?_⟩
    intro y hy
    rcases Sym2.mem_iff.mp hy with rfl | rfl
    · exact mem_biUnion.mpr ⟨X,hX.2.1,ha⟩
    · exact mem_biUnion.mpr ⟨Y,hX.2.2,hb⟩
  have hadj : M.Adj a b :=
    edgeGraph_adj.mpr ⟨P.pre_rest hf hi,mt Sym2.mk_isDiag_iff.mpr hnd⟩
  exact ((hXY a ha).trans hadj.reachable).trans (inner hX.2.2 hb hw)

end RecursiveTSP.Price.Grid.Schedules
