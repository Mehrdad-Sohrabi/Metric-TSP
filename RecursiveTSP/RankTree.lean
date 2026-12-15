import RecursiveTSP.SiteOrder

/-!
# A single Kruskal order implementing all purchases

Labels are processed by price interval. Inside an interval the unremoved
graph comes first, followed by sites in restoration order. At each site
process the mate labels, then attachments at V, then attachments at U.
Within each class, cheaper labels have priority. This order allows a
spanning tree to be chosen once while certifying all lower prefixes.
-/

noncomputable section
namespace RecursiveTSP.Price.Grid

open TSPGap Finset Classical SimpleGraph

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x}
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

theorem Greedy.across (h : Greedy k T) {S : Shore n} (he : e ∈ cutEdges S) :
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

def band (d : Grid c x) (e : Sym2 (Fin n)) : ℝ := if 0 < c e then d.s (d.index e) else 0

theorem strict_price (d : Grid c x) : StrictMono d.s := by
  intro i j h
  apply lt_of_lt_of_le _ (d.monotone (show i+1 ≤ j by omega))
  rw [d.succ]
  linarith only [d.positive i]

theorem band_lt (d : Grid c x) {i : ℤ} : d.band e < d.s i ↔ c e < d.s i := by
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

theorem band_eq (d : Grid c x) {i : ℤ} :
    d.band e = d.s i ↔ d.s i ≤ c e ∧ c e < d.s (i+1) := by
  constructor
  · intro h
    refine ⟨le_of_not_gt (fun hh => (d.band_lt.mpr hh).ne h),d.band_lt.mp ?_⟩
    rw [h]
    exact d.strict_price (by omega)
  · rintro ⟨hl,hh⟩
    rw [band,ite_eq_left ((d.positive _).trans_le hl),d.index_unique hl hh]

theorem cheaper_band (d : Grid c x) (h : d.band f < d.band e) : c f < c e := by
  by_cases hp : 0 < c e
  · rw [band.eq_def d e,ite_eq_left hp] at h
    exact (d.band_lt.mp h).trans_le (d.index_spec _ hp).1
  · rw [band.eq_def d e,ite_eq_right hp,band] at h
    split at h
    · exact ((d.positive _).not_gt h).elim
    · exact (lt_irrefl _ h).elim

theorem Cell.no_cut {A : Shore n} {i : ℤ} (h : d.Cell i A) (he : d.band e < d.s i) :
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
  if e ∈ cutEdges (P.V i) then (if e ∈ cutEdges (P.U i) then 0 else 1) else 2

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
end RecursiveTSP.Price.Grid
