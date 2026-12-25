import RecursiveTSP.AttachmentCuts

/-!
# The actual purchased labels

Kruskal's prefix property forces a cheapest UV label, a V-to-C attachment,
and a cheapest attachment at V among all components. The last two
purchases may coincide. The third one is only used for low-link counting.
-/
noncomputable section
namespace RecursiveTSP.Price.Grid.Schedules

open TSPGap Finset Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {hx : x ∈ subtourLP n}
  (P : Schedules d hx) {i j : Fin P.m} {f e : Sym2 (Fin n)} {T : Labels n}

theorem kind_zero (hs : P.stage e = i.val+1) :
    P.kind e = 0 ↔ e ∈ betweenEdges (P.U i) (P.V i) := by
  change _ ↔ e ∈ betweenEdges (P.step i).U (P.step i).V
  rw [(P.avail i).between_eq,mem_inter,(P.stage_spec hs).2]
  change P.kindAt i e = 0 ↔ e ∈ cutEdges (P.U i) ∧ e ∈ cutEdges (P.V i)
  unfold kindAt
  split_ifs <;> simp_all only [and_true,and_false]

theorem kind_one (hs : P.stage e = i.val+1) :
    P.kind e = 1 ↔ e ∈ cutEdges (P.V i) ∧ e ∉ cutEdges (P.U i) := by
  rw [(P.stage_spec hs).2]
  unfold kindAt
  split_ifs <;> simp_all only [and_true,and_false,false_and,not_true_eq_false,not_false_eq_true]
  decide

theorem kind_one_cross (hs : P.stage e = i.val+1) (hk : P.kind e = 1) :
    e ∈ cutEdges (P.U i ∪ P.V i) := by
  obtain ⟨hv,hu⟩ := (P.kind_one hs).mp hk
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_cutEdges_iff''.mp hv
  have hn := disjoint_left.mp (Region.Step.disjoint_uv (P.avail i)).symm ha
  exact mem_cutEdges_pair.mpr (.inl ⟨mem_union.mpr (.inr ha),fun hh =>
    (mem_union.mp hh).elim (fun h => hu (mem_cutEdges_pair.mpr (.inr ⟨h,hn⟩))) (mem_compl.mp hb)⟩)

theorem kind_one_link (hs : P.stage e = i.val+1) (hk : P.kind e = 1)
    (hc : e ∈ cutEdges (P.C i)) : e ∈ betweenEdges (P.V i) (P.C i) := by
  obtain ⟨hv,-⟩ := (P.kind_one hs).mp hk
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_cutEdges_iff''.mp hv
  rcases mem_cutEdges_pair.mp hc with hh | hh
  · exact (disjoint_left.mp (P.avail i).rightC ha hh.1).elim
  · exact mem_betweenEdges_pair.mpr (.inl ⟨ha,hh.1⟩)

theorem stage_witness {A B : Shore n} (ha : A ⊆ P.live i) (hb : B ⊆ P.live i)
    (hband : d.s (P.site i).level ≤ c e) (he : e ∈ d.F ((P.site i).level+1))
    (hl : e ∈ betweenEdges A B) (ht : e ∈ P.touches i) : P.stage e = i.val+1 := by
  refine P.stage_live_touch (d.band_eq.mpr ⟨hband,(mem_filter.mp he).2⟩) ?_ ht
  refine mem_insideEdges.mpr ⟨(mem_filter.mp (mem_filter.mp he).1).2,?_⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp hl).2
  intro w hw
  rcases Sym2.mem_iff.mp hw with rfl | rfl
  · exact ha hu
  · exact hb hv

theorem has_mate (i : Fin P.m) :
    ∃ e, P.stage e = i.val+1 ∧ P.kind e = 0 ∧ e ∈ cutEdges (P.U i) := by
  obtain ⟨e,he⟩ := (P.avail i).adj.2
  obtain ⟨hl,he⟩ := mem_inter.mp he
  have hu := (mem_inter.mp ((P.avail i).between_eq ▸ hl)).1
  have hs := P.stage_witness (P.U_live i) (P.V_live i)
    ((P.U_cell i).price (Region.Step.disjoint_uv (P.avail i)) hl) he hl
      (mem_union.mpr (.inl hu))
  exact ⟨e,hs,(P.kind_zero hs).mpr hl,hu⟩

theorem has_attachment (i : Fin P.m) :
    ∃ e, P.stage e = i.val+1 ∧ P.kind e = 1 ∧ e ∈ cutEdges (P.C i) := by
  obtain ⟨A,ha,h⟩ := (P.avail i).touchV
  obtain ⟨e,he⟩ := h.2
  obtain ⟨hl,he⟩ := mem_inter.mp he
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp hl).2
  have hv' : v ∈ P.C i := mem_biUnion.mpr ⟨A,ha,hv⟩
  have hl' : s(u,v) ∈ betweenEdges (P.V i) (P.C i) := mem_betweenEdges_pair.mpr (.inl ⟨hu,hv'⟩)
  have hd := (P.avail i).rightC
  have hV : s(u,v) ∈ cutEdges (P.V i) :=
    mem_cutEdges_pair.mpr (.inl ⟨hu,disjoint_left.mp hd.symm hv'⟩)
  have hU : s(u,v) ∉ cutEdges (P.U i) := by
    rw [mem_cutEdges_pair]
    exact fun h' => h'.elim
      (fun hh => disjoint_left.mp (Region.Step.disjoint_uv (P.avail i)) hh.1 hu)
      (fun hh => disjoint_left.mp (P.avail i).leftC hh.1 hv')
  have hs := P.stage_witness (P.V_live i) ((P.C_sub i).trans (P.rest_sub i))
    ((P.V_cell i).price hd hl') he hl' (mem_union.mpr (.inr hV))
  exact ⟨_,hs,(P.kind_one hs).mpr ⟨hV,hU⟩,
    mem_cutEdges_pair.mpr (.inr ⟨hv',disjoint_left.mp hd hu⟩)⟩

/-- A cut disjoint from the lower prefix forces the cheapest remaining
class that crosses it to be represented in the greedy tree. -/
theorem force_link (hT : Greedy P.priorityKey T) (i : Fin P.m) (S : Shore n) (k : ℕ)
    (hne : ∃ e, P.stage e = i.val+1 ∧ P.kind e = k ∧ e ∈ cutEdges S)
    (hpre : ∀ e ∈ P.pre i, e ∉ cutEdges S)
    (hkind : ∀ e, P.stage e = i.val+1 → e ∈ cutEdges S → k ≤ P.kind e) :
    ∃ e ∈ T, P.stage e = i.val+1 ∧ P.kind e = k ∧ e ∈ cutEdges S ∧
      ∀ f, P.stage f = i.val+1 → P.kind f = k → f ∈ cutEdges S → c e ≤ c f := by
  let L := (cutEdges S).filter (fun e => P.stage e = i.val+1 ∧ P.kind e = k)
  obtain ⟨e,hs,hk,hc⟩ := hne
  obtain ⟨g,hg,hmin⟩ := L.exists_min_image c ⟨e,mem_filter.mpr ⟨hc,hs,hk⟩⟩
  obtain ⟨hc',hs',hk'⟩ := mem_filter.mp hg
  obtain ⟨f,hf,hcut,hkey⟩ := hT.across hc'
  rw [P.priority_le,(P.stage_spec hs').1.1,hs',hk'] at hkey
  have hbad : f ∉ P.pre i := fun h => hpre f h hcut
  have hedge := cutEdges_subset_edgeFinset'' S hcut
  rcases hkey with hb | ⟨hb,hkey⟩
  · exact (hbad (mem_filter.mpr ⟨hedge,.inl hb⟩)).elim
  rcases hkey with hp | ⟨hs'',hkey⟩
  · exact (hbad (mem_filter.mpr ⟨hedge,.inr ⟨hb,Nat.le_of_lt_succ hp⟩⟩)).elim
  rcases hkey with hk'' | ⟨hk'',hle⟩
  · exact ((hkind _ hs'' hcut).not_gt hk'').elim
  exact ⟨f,hf,hs'',hk'',hcut,fun g hg hk hc =>
    hle.trans (hmin _ (mem_filter.mpr ⟨hc,hg,hk⟩))⟩

theorem kind_zero_cut (hs : P.stage e = i.val+1) (hk : P.kind e = 0) :
    e ∈ cutEdges (P.U i) ∧ e ∉ cutEdges (P.C i) ∧ e ∉ cutEdges (P.U i ∪ P.V i) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp ((P.kind_zero hs).mp hk)).2
  have hl : u ∈ P.U i ∪ P.V i := mem_union.mpr (.inl hu)
  have hr : v ∈ P.U i ∪ P.V i := mem_union.mpr (.inr hv)
  exact ⟨mem_cutEdges_pair.mpr (.inl
    ⟨hu,disjoint_left.mp (Region.Step.disjoint_uv (P.avail i)).symm hv⟩),
    fun h => (mem_cutEdges_pair.mp h).elim (fun h => disjoint_left.mp (P.avail i).leftC hu h.1)
      (fun h => disjoint_left.mp (P.avail i).rightC hv h.1),
    fun h => (mem_cutEdges_pair.mp h).elim (fun h => h.2 hr) (fun h => h.2 hl)⟩

theorem get_mate (hT : Greedy P.priorityKey T) (i : Fin P.m) :
    ∃ e ∈ T, P.stage e = i.val+1 ∧ P.kind e = 0 ∧
      ∀ f, P.stage f = i.val+1 → P.kind f = 0 → c e ≤ c f := by
  obtain ⟨e,he,hs,hk,-,hmin⟩ := P.force_link hT i (P.U i) 0 (P.has_mate i)
    (fun _ h h' => P.pre_avoids h le_rfl rfl (mem_union.mpr (.inl h'))) (fun _ _ _ => Nat.zero_le _)
  exact ⟨e,he,hs,hk,fun f hf hk' => hmin f hf hk' (P.kind_zero_cut hf hk').1⟩

theorem get_attachment (hT : Greedy P.priorityKey T) (i : Fin P.m) :
    ∃ e ∈ T, P.stage e = i.val+1 ∧ P.kind e = 1 ∧ e ∈ betweenEdges (P.V i) (P.C i) := by
  obtain ⟨e,he,hs,hk,hc,-⟩ := P.force_link hT i (P.C i) 1 (P.has_attachment i)
    (fun _ h => P.pre_avoids_C h)
    (fun _ hs hc => Nat.pos_of_ne_zero fun hk => (P.kind_zero_cut hs hk).2.1 hc)
  exact ⟨e,he,hs,hk,P.kind_one_link hs hk hc⟩

theorem get_preferred (hT : Greedy P.priorityKey T) (i : Fin P.m) :
    ∃ e ∈ T, P.stage e = i.val+1 ∧ P.kind e = 1 ∧
      ∀ f, P.stage f = i.val+1 → P.kind f = 1 → c e ≤ c f := by
  obtain ⟨g,hg,hg',-⟩ := P.has_attachment i
  obtain ⟨e,he,hs,hk,-,hmin⟩ := P.force_link hT i (P.U i ∪ P.V i) 1
    ⟨g,hg,hg',P.kind_one_cross hg hg'⟩ (fun _ h => P.pre_avoids_pair h)
    (fun _ hs hc => Nat.pos_of_ne_zero fun hk => (P.kind_zero_cut hs hk).2.2 hc)
  exact ⟨e,he,hs,hk,fun f hf hk' => hmin f hf hk' (P.kind_one_cross hf hk')⟩

end RecursiveTSP.Price.Grid.Schedules
