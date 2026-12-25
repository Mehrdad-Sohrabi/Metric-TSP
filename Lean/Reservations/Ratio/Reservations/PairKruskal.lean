/-
Adapted from [GST26a] (`GSTmetric`), Mehrdad-Sohrabi/Metric-TSP, commit 70eaf8c0, Apache-2.0.
Kruskal order, attachment cuts, and tree splitting adapted from RankTree,
Contraction, AttachmentCuts, SiteLinks and ScheduleTree. The second class
consists exactly of edges from W to the principal component.
-/
import Reservations.PairOrder

noncomputable section
set_option maxHeartbeats 1300000
namespace Reservations.Bands

open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Bands c x}
  {hx : x ∈ subtourLP n} {f e : Sym2 (Fin n)}

section Greedy

variable {α : Type*} [LinearOrder α] {k : Sym2 (Fin n) → α} {T : Labels n}

def Down (k : Sym2 (Fin n) → α) (L : Labels n) : Prop :=
  L ⊆ edgeFinset n ∧ ∀ e ∈ L, ∀ f ∈ edgeFinset n, k f ≤ k e → f ∈ L

structure Greedy (k : Sym2 (Fin n) → α) (T : Labels n) : Prop where
  tree : IsSpanningTree n T
  prefix_reach : ∀ L, Down k L → (edgeGraph (T ∩ L)).Reachable = (edgeGraph L).Reachable

theorem exists_greedy (hn : 1 ≤ n) (k : Sym2 (Fin n) → α) : ∃ T, Greedy k T := by
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let C := (univ : Finset (Labels n)).filter (Down k)
  have sub : ∀ L ∈ C, L ⊆ edgeFinset n := fun _ h => (mem_filter.mp h).2.1
  have chain : ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A := by
    intro A ha B hb
    by_cases hs : A ⊆ B
    · exact .inl hs
    obtain ⟨e,he,he'⟩ := Set.not_subset.mp hs
    refine .inr (fun f hf => (mem_filter.mp ha).2.2 e he f (sub B hb hf) ?_)
    exact le_of_not_ge fun h => he' ((mem_filter.mp hb).2.2 f hf e (sub A ha he) h)
  obtain ⟨A,hA,hac,hr⟩ := exists_acyclic_of_chain C sub chain
  have hs : A ⊆ edgeFinset n := by
    intro e he
    obtain ⟨L,hl,h⟩ := mem_biUnion.mp (hA he)
    exact sub L hl h
  have hc : (edgeGraph A).Connected := by
    have h := hr _ (mem_filter.mpr ⟨mem_univ (edgeFinset n),Subset.rfl,fun _ _ _ hf _ => hf⟩)
    rw [inter_eq_left.mpr hs, edgeGraph_edgeFinset] at h
    exact ⟨fun u v => by rw [h]; exact connected_top.preconnected u v⟩
  have ht : (edgeGraph A).IsTree := ⟨hc,hac⟩
  have hcard := ht.card_edgeFinset
  rw [edgeFinset_edgeGraph hs,Fintype.card_fin] at hcard
  exact ⟨A,⟨fun _ h => (mem_filter.mp (hs h)).2,by omega,hc⟩,
    fun L h => hr L (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem Greedy.across (h : Greedy k T) {S : Piece n} (he : e ∈ cutEdges S) :
    ∃ f ∈ T, f ∈ cutEdges S ∧ k f ≤ k e := by
  let L := (edgeFinset n).filter fun f => k f ≤ k e
  have hd : Down k L := ⟨filter_subset _ _,fun _ hh _ hf hle =>
    mem_filter.mpr ⟨hf,hle.trans (mem_filter.mp hh).2⟩⟩
  have hm : e ∈ L := mem_filter.mpr ⟨cutEdges_subset_edgeFinset'' _ he,le_rfl⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp he
  have huv : u ≠ v := fun eq => (mem_compl.mp hv) (eq ▸ hu)
  have hr : (edgeGraph (T ∩ L)).Reachable u v := by
    rw [h.prefix_reach _ hd]
    exact (edgeGraph_adj.mpr ⟨hm,huv⟩).reachable
  obtain ⟨p⟩ := hr
  obtain ⟨a,_,ha,hb⟩ := p.exists_boundary_dart (S : Set (Fin n)) hu (mem_compl.mp hv)
  obtain ⟨ht,hl⟩ := mem_inter.mp (edgeGraph_adj.mp a.adj).1
  exact ⟨_,ht,mem_cutEdges_pair.mpr (.inl ⟨ha,hb⟩),(mem_filter.mp hl).2⟩

end Greedy

def band (d : Bands c x) (e : Sym2 (Fin n)) : ℝ := if 0 < c e then d.s (d.index e) else 0

theorem strict_price (d : Bands c x) : StrictMono d.s := by
  intro i j h
  apply lt_of_lt_of_le _ (d.monotone (show i+1 ≤ j by omega))
  rw [d.succ]
  linarith only [d.positive i]

theorem band_lt (d : Bands c x) {i : ℤ} : d.band e < d.s i ↔ c e < d.s i := by
  unfold band
  split
  · rename_i h
    have hh := d.index_spec _ h
    constructor
    · intro hl
      have hi := d.strict_price.lt_iff_lt.mp hl
      exact hh.2.trans_le (d.monotone (by omega))
    · exact fun hl => hh.1.trans_lt hl
  · rename_i h
    exact iff_of_true (d.positive _) ((le_of_not_gt h).trans_lt (d.positive _))

theorem band_eq (d : Bands c x) {i : ℤ} :
    d.band e = d.s i ↔ d.s i ≤ c e ∧ c e < d.s (i+1) := by
  constructor
  · intro h
    refine ⟨le_of_not_gt (fun hh => (d.band_lt.mpr hh).ne h),d.band_lt.mp ?_⟩
    rw [h]
    exact d.strict_price (by omega)
  · rintro ⟨hl,hh⟩
    rw [band,ite_eq_left ((d.positive _).trans_le hl),d.index_unique hl hh]

theorem cheaper_band (d : Bands c x) (h : d.band f < d.band e) : c f < c e := by
  by_cases hp : 0 < c e
  · rw [band.eq_def d e,ite_eq_left hp] at h
    exact (d.band_lt.mp h).trans_le (d.index_spec _ hp).1
  · rw [band.eq_def d e,ite_eq_right hp,band] at h
    split at h
    · exact ((d.positive _).not_gt h).elim
    · exact (lt_irrefl _ h).elim

theorem Cell.no_cut {A : Piece n} {i : ℤ} (h : d.Cell i A) (he : d.band e < d.s i) :
    e ∉ cutEdges A := by
  intro hg
  have hm : e ∈ d.F i := mem_filter.mpr ⟨cutEdges_subset_edgeFinset'' _ hg,d.band_lt.mp he⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp hg
  have huv : u ≠ v := fun eq => (mem_compl.mp hv) (eq ▸ hu)
  exact (mem_compl.mp hv) (h.absorb hu (edgeGraph_adj.mpr ⟨hm,huv⟩).reachable)

namespace Schedules

variable (P : Schedules d hx) {i j : Fin P.m}

def hits (e : Sym2 (Fin n)) : Finset (Fin P.m) :=
  univ.filter (fun i => d.band e = d.s (P.site i).level ∧ e ∈ P.touches i)

def stage (e : Sym2 (Fin n)) : ℕ :=
  if h : (P.hits e).Nonempty then ((P.hits e).max' h).val + 1 else 0

def kindAt (i : Fin P.m) (e : Sym2 (Fin n)) : ℕ :=
  if e ∈ betweenEdges (P.U i) (P.V i) then 0 else
  if e ∈ betweenEdges (P.V i) (P.C i) then 1 else 2

def kind (e : Sym2 (Fin n)) : ℕ :=
  if h : (P.hits e).Nonempty then P.kindAt ((P.hits e).max' h) e else 0

def priorityKey (e : Sym2 (Fin n)) : ℝ ×ₗ ℕ ×ₗ ℕ ×ₗ ℝ :=
  toLex (d.band e, toLex (P.stage e, toLex (P.kind e, c e)))

theorem priority_le :
    P.priorityKey f ≤ P.priorityKey e ↔ d.band f < d.band e ∨
      d.band f = d.band e ∧ (P.stage f < P.stage e ∨
        P.stage f = P.stage e ∧ (P.kind f < P.kind e ∨
          P.kind f = P.kind e ∧ c f ≤ c e)) := by
  simp only [priorityKey,Prod.Lex.le_iff,ofLex_toLex]

theorem stage_hit (h : i ∈ P.hits e) : i.val < P.stage e := by
  have hn : (P.hits e).Nonempty := ⟨i,h⟩
  rw [stage,dite_eq_left hn]
  exact Nat.lt_succ_of_le ((P.hits e).le_max' i h)

theorem stage_spec (he : P.stage e = i.val + 1) :
    (d.band e = d.s (P.site i).level ∧ e ∈ P.touches i) ∧ P.kind e = P.kindAt i e := by
  unfold stage at he
  split at he
  · rename_i hh
    have h : (P.hits e).max' hh = i := Fin.ext (Nat.succ.inj he)
    subst i
    exact ⟨(mem_filter.mp ((P.hits e).max'_mem hh)).2,by rw [kind,dite_eq_left hh]⟩
  · omega

theorem stage_zero (he : P.stage e = 0) : P.kind e = 0 := by
  unfold stage at he
  split at he
  · omega
  · rename_i hh
    rw [kind,dite_eq_right hh]

theorem stage_cases (e : Sym2 (Fin n)) :
    P.stage e = 0 ∨ ∃ i : Fin P.m, P.stage e = i.val+1 := by
  unfold stage
  split
  · rename_i h
    exact .inr ⟨(P.hits e).max' h,rfl⟩
  · exact .inl rfl

theorem stage_live (he : d.band e = d.s (P.site i).level) (h : e ∈ insideEdges (P.live i)) :
    P.stage e ≤ i.val + 1 := by
  rcases P.stage_cases e with h' | ⟨j,h'⟩
  · omega
  obtain ⟨⟨hb,ht⟩,-⟩ := P.stage_spec h'
  have he' := d.strict_price.injective (he.symm.trans hb)
  have hji : j ≤ i := le_of_not_gt fun hlt => P.avoids_later hlt he' h ht
  rw [h']
  exact Nat.succ_le_succ hji

theorem stage_live_touch (he : d.band e = d.s (P.site i).level) (h : e ∈ insideEdges (P.live i))
    (ht : e ∈ P.touches i) : P.stage e = i.val + 1 :=
  le_antisymm (P.stage_live he h) (P.stage_hit (mem_filter.mpr ⟨mem_univ _,he,ht⟩))

end Schedules
end Reservations.Bands

namespace Reservations.Bands
theorem propagate_reachable {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : G.Reachable a b) (P : V → Prop) (ha : P a)
    (step : ∀ u v, P u → G.Adj u v → P v) : P b := by
  by_contra hn
  obtain ⟨p⟩ := h
  obtain ⟨d,-,hf,ht⟩ := p.exists_boundary_dart {w | P w} ha hn
  exact ht (step _ _ hf d.adj)

end Reservations.Bands
namespace Reservations.Bands.Schedules

open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Bands c x} {hx : x ∈ subtourLP n}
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
  have aux {A : Piece n} (ha : A ∈ (P.step i).ends) : e ∉ cutEdges A := by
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
  have inner {A : Piece n} (h : A ∈ (P.step i).rest) {a b : Fin n} (ha : a ∈ A) (hb : b ∈ A) :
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

end Reservations.Bands.Schedules

namespace Reservations.Bands.Schedules

open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Bands c x} {hx : x ∈ subtourLP n}
  (P : Schedules d hx) {i j : Fin P.m} {f e : Sym2 (Fin n)} {T : Labels n}


theorem kind_zero (hs : P.stage e = i.val+1) :
    P.kind e = 0 ↔ e ∈ betweenEdges (P.U i) (P.V i) := by
  rw [(P.stage_spec hs).2]
  unfold kindAt
  split_ifs <;> simp_all

theorem kind_one (hs : P.stage e = i.val+1) :
    P.kind e = 1 ↔ e ∈ betweenEdges (P.V i) (P.C i) := by
  have disj : e ∈ betweenEdges (P.U i) (P.V i) → e ∉ betweenEdges (P.V i) (P.C i) := by
    intro h
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp h).2
    intro h'
    rcases mem_betweenEdges_pair.mp h' with h''|h''
    · exact disjoint_left.mp (Region.Step.disjoint_uv (P.avail i)) hu h''.1
    · exact disjoint_left.mp (P.avail i).leftC hu h''.2
  rw [(P.stage_spec hs).2]
  unfold kindAt
  split_ifs <;> simp_all
theorem stage_witness {A B : Piece n} (ha : A ⊆ P.live i) (hb : B ⊆ P.live i)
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

  have hs := P.stage_witness (P.V_live i) ((P.C_sub i).trans (P.rest_sub i))
    ((P.V_cell i).price hd hl') he hl' (mem_union.mpr (.inr hV))
  exact ⟨_,hs,(P.kind_one hs).mpr hl',
    mem_cutEdges_pair.mpr (.inr ⟨hv',disjoint_left.mp hd hu⟩)⟩

/-- A cut disjoint from the lower prefix forces the cheapest remaining
class that crosses it to be represented in the greedy tree. -/
theorem force_link (hT : Greedy P.priorityKey T) (i : Fin P.m) (S : Piece n) (k : ℕ)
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
    ∃ e ∈ T, P.stage e = i.val+1 ∧ P.kind e = 1 ∧
      ∀ f, P.stage f = i.val+1 → P.kind f = 1 → c e ≤ c f := by
  obtain ⟨e,he,hs,hk,-,hmin⟩ := P.force_link hT i (P.C i) 1 (P.has_attachment i)
    (fun _ h => P.pre_avoids_C h)
    (fun _ hs hc => Nat.pos_of_ne_zero fun hk => (P.kind_zero_cut hs hk).2.1 hc)
  refine ⟨e,he,hs,hk,fun f hf hk' => hmin f hf hk' ?_⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp ((P.kind_one hf).mp hk')).2
  exact mem_cutEdges_pair.mpr (.inr ⟨hv,disjoint_left.mp (P.avail i).rightC hu⟩)

end Reservations.Bands.Schedules
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Bands c x} {hx : x ∈ subtourLP n}
  (P : Schedules d hx) {i j : Fin P.m} {e : Sym2 (Fin n)} {T : Labels n}

theorem earlier_pre (he : e ∈ edgeFinset n) (hs : P.stage e = j.val+1)
    (h : j < i) : e ∈ P.pre i := by
  refine mem_filter.mpr ⟨he,?_⟩
  rw [(P.stage_spec hs).1.1,hs]
  rcases P.rank h with hl | ⟨hl,-⟩
  · exact .inl (d.strict_price hl)
  · exact .inr ⟨congrArg d.s hl,h⟩

theorem index_pre (he : e ∈ P.pre i) (hs : P.stage e = j.val+1) : j < i := by
  rcases (mem_filter.mp he).2 with hl | ⟨-,hl⟩
  · rw [(P.stage_spec hs).1.1] at hl
    have h := d.strict_price.lt_iff_lt.mp hl
    rcases lt_trichotomy i j with h' | rfl | h'
    · have := P.rank h'
      omega
    · exact (lt_irrefl _ h).elim
    · exact h'
  · omega

theorem split_tree {a b : Fin P.m → Sym2 (Fin n)}
    (ha : ∀ i, a i ∈ T ∧ P.stage (a i) = i.val+1 ∧ P.kind (a i) = 0)
    (hb : ∀ i, b i ∈ T ∧ P.stage (b i) = i.val+1 ∧ P.kind (b i) = 1) :
    ∃ G : Edges n, G + copies univ a + copies univ b = T.val := by
  have nodup {f : Fin P.m → Sym2 (Fin n)} (h : ∀ i, P.stage (f i) = i.val+1) :
      (copies univ f).Nodup := by
    refine Multiset.Nodup.map ?_ univ.nodup
    intro i j he
    exact Fin.ext (Nat.succ.inj ((h i).symm.trans ((congrArg P.stage he).trans (h j))))
  have hd : Disjoint (copies univ a) (copies univ b) := by
    refine Multiset.disjoint_left.mpr fun {e} h h' => ?_
    obtain ⟨i,_,rfl⟩ := mem_copies.mp h
    obtain ⟨j,_,he⟩ := mem_copies.mp h'
    have hh := congrArg P.kind he
    rw [(ha i).2.2,(hb j).2.2] at hh
    omega
  have hle : copies univ a + copies univ b ≤ T.val := by
    refine (Multiset.le_iff_subset (Multiset.nodup_add.mpr
      ⟨nodup (fun i => (ha i).2.1),nodup (fun i => (hb i).2.1),hd⟩)).mpr ?_
    intro e he
    rcases Multiset.mem_add.mp he with he | he
    · obtain ⟨i,_,rfl⟩ := mem_copies.mp he
      exact (ha i).1
    · obtain ⟨i,_,rfl⟩ := mem_copies.mp he
      exact (hb i).1
  exact ⟨T.val - (copies univ a + copies univ b), by rw [add_assoc,tsub_add_cancel_of_le hle]⟩

theorem reach_before {a b : Fin P.m → Sym2 (Fin n)} {G : Edges n}
    (hT : Greedy P.priorityKey T) (hG : G + copies univ a + copies univ b = T.val)
    (ha : ∀ i, P.stage (a i) = i.val+1) (hb : ∀ i, P.stage (b i) = i.val+1)
    {u v : Fin n} (h : (edgeGraph (P.pre i)).Reachable u v) :
    (support (before G a b i)).Reachable u v := by
  rw [← hT.prefix_reach _ (P.pre_down i)] at h
  refine h.mono ?_
  intro u v h
  obtain ⟨h,hne⟩ := edgeGraph_adj.mp h
  obtain ⟨ht,he⟩ := mem_inter.mp h
  have hh : s(u,v) ∈ T.val := ht
  rw [← hG,Multiset.mem_add,Multiset.mem_add] at hh
  rw [support,SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_,hne⟩
  change s(u,v) ∈ before G a b i
  rw [before,Multiset.mem_add,Multiset.mem_add]
  rcases hh with (hh | hh) | hh
  · exact .inl (.inl hh)
  · obtain ⟨j,_,hj⟩ := mem_copies.mp hh
    exact .inl (.inr (mem_copies.mpr ⟨j,mem_Iio.mpr
      (P.index_pre he (hj ▸ ha j)),hj⟩))
  · obtain ⟨j,_,hj⟩ := mem_copies.mp hh
    exact .inr (mem_copies.mpr ⟨j,mem_Iio.mpr (P.index_pre he (hj ▸ hb j)),hj⟩)

end Reservations.Bands.Schedules
