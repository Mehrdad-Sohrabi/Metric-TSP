import RecursiveTSP.RankTree

/-!
# The low forest of a priority Kruskal tree

At a given threshold retain the earlier price intervals and the
unremoved part of the current interval below the threshold. This is a
prefix of the order used by the tree, so its connected components are
unchanged when intersected with the purchased tree.
-/
noncomputable section
namespace RecursiveTSP.Price.Grid

open TSPGap Finset Classical Pricing

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x}
  {hx : x ∈ subtourLP n} {e f : Sym2 (Fin n)} {t : ℝ} {T : Labels n}

private theorem band_below (d : Grid c x) (ht : 0 < t) (he : c e < t) : d.band e < t := by
  unfold band
  split
  · rename_i h
    exact (d.index_spec _ h).1.trans_lt he
  · exact ht

private theorem band_above (d : Grid c x) (ht : 0 < t) (h : 1.0046*d.band e < t) :
    c e < t := by
  unfold band at h
  split at h
  · rename_i he
    have he' := (d.index_spec e he).2
    rw [d.succ] at he'
    exact he'.trans h
  · rename_i he
    exact (not_lt.mp he).trans_lt ht

private theorem earlier_band (d : Grid c x) (h : d.band f < d.band e) :
    1.0046*d.band f ≤ d.band e := by
  by_cases hf : 0 < c f
  · rw [band.eq_def d f,ite_eq_left hf] at h ⊢
    by_cases he : 0 < c e
    · rw [band.eq_def d e,ite_eq_left he] at h ⊢
      rw [← d.succ]
      exact d.monotone (Int.add_one_le_of_lt (d.strict_price.lt_iff_lt.mp h))
    · rw [band.eq_def d e,ite_eq_right he] at h
      exact ((d.positive _).not_gt h).elim
  · rw [band.eq_def d f,ite_eq_right hf] at h ⊢
    rw [mul_zero]
    exact h.le

namespace Schedules
variable (P : Schedules d hx) {i j : Fin P.m}

def lowPrefix (t : ℝ) := (low c t).filter fun e =>
  P.stage e = 0 ∨ 1.0046*d.band e < t

theorem lowPrefix_down (ht : 0 < t) : Down P.priorityKey (P.lowPrefix t) := by
  refine ⟨(filter_subset _ _).trans (low_subset c t),?_⟩
  intro e he f hf hle
  obtain ⟨hl,hs⟩ := mem_filter.mp he
  have he' := (mem_filter.mp hl).2
  have fin (h : 1.0046*d.band f < t) : f ∈ P.lowPrefix t :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨hf,band_above _ ht h⟩,Or.inr h⟩
  rcases P.priority_le.mp hle with h | ⟨hb,h⟩
  · exact fin ((earlier_band d h).trans_lt (band_below d ht he'))
  rcases hs with hs | hs
  · have hf' : P.stage f = 0 := by omega
    rw [P.stage_zero hf',P.stage_zero hs] at h
    have hc : c f ≤ c e := by simpa only [hf',hs,lt_self_iff_false,false_or,true_and] using h
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hf,hc.trans_lt he'⟩,Or.inl hf'⟩
  · exact fin (hb.symm ▸ hs)

theorem active_price (hi : i ∈ active P.p t) :
    d.s (P.site i).level < t ∧ t ≤ d.s ((P.site i).level+1) := by
  rw [d.succ]
  exact (mem_filter.mp hi).2

theorem active_same (hi : i ∈ active P.p t) (hj : j ∈ active P.p t) :
    (P.site i).level = (P.site j).level := by
  have hi' := P.active_price hi
  have hj' := P.active_price hj
  have h := d.strict_price.lt_iff_lt.mp (hi'.1.trans_le hj'.2)
  have h' := d.strict_price.lt_iff_lt.mp (hj'.1.trans_le hi'.2)
  omega

theorem lower_prefix (hi : i ∈ active P.p t) : d.F (P.site i).level ⊆ P.lowPrefix t := by
  intro e he
  obtain ⟨hm,hl⟩ := mem_filter.mp he
  have ht := (P.active_price hi).1
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hm,hl.trans ht⟩,Or.inr ?_⟩
  by_cases hp : 0 < c e
  · have h := d.band_lt.mpr hl
    rw [band.eq_def d e,ite_eq_left hp] at h ⊢
    rw [← d.succ]
    exact lt_of_le_of_lt (d.monotone (Int.add_one_le_of_lt (d.strict_price.lt_iff_lt.mp h))) ht
  · rw [band.eq_def d e,ite_eq_right hp,mul_zero]
    exact (d.positive _).trans ht

theorem prefix_avoids (hi : i ∈ active P.p t) (he : e ∈ P.lowPrefix t) :
    e ∉ P.touches i := by
  intro hh
  obtain ⟨hl,hst⟩ := mem_filter.mp he
  have hp := P.active_price hi
  have hle : d.s (P.site i).level ≤ d.band e := by
    by_contra! h
    exact (mem_union.mp hh).elim ((P.U_cell i).no_cut h) ((P.V_cell i).no_cut h)
  have hb := d.band_eq.mpr ⟨le_of_not_gt (fun h => hle.not_gt (d.band_lt.mpr h)),
    (mem_filter.mp hl).2.trans_le hp.2⟩
  rcases hst with h | h
  · have hh' := P.stage_hit (mem_filter.mpr ⟨mem_univ i,hb,hh⟩)
    omega
  · rw [hb,← d.succ] at h
    exact hp.2.not_gt h

theorem prefix_stage (hi : i ∈ active P.p t) (he : e ∈ P.lowPrefix t) :
    P.stage e ≠ i.val + 1 := fun h => P.prefix_avoids hi he (P.stage_spec h).1.2

def billing (t : ℝ) (i : Fin P.m) := (low c t).filter fun e => P.stage e = i.val + 1

theorem prefix_cover (hT : Greedy P.priorityKey T) (ht : 0 < t) :
    low c t ⊆ withinCells (T ∩ P.lowPrefix t) ∪ (active P.p t).biUnion (P.billing t) := by
  intro e he
  apply mem_union.mpr
  by_cases hm : e ∈ P.lowPrefix t
  · apply Or.inl
    induction e using Sym2.ind with
    | _ u v =>
      have hdiag := (mem_filter.mp (low_subset c t he)).2
      have hne := mt Sym2.mk_isDiag_iff.mpr hdiag
      have hr : (edgeGraph (T ∩ P.lowPrefix t)).Reachable u v := by
        rw [hT.prefix_reach _ (P.lowPrefix_down ht)]
        exact (edgeGraph_adj.mpr ⟨hm,hne⟩).reachable
      let C := (edgeGraph (T ∩ P.lowPrefix t)).connectedComponentMk u
      refine mem_biUnion.mpr ⟨C,mem_univ _,mem_insideEdges.mpr ⟨?_,?_⟩⟩
      · exact hdiag
      intro w hw
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact mem_compVerts.mpr rfl
      · exact mem_compVerts.mpr (SimpleGraph.ConnectedComponent.sound hr).symm
  apply Or.inr
  rcases P.stage_cases e with h | ⟨i,h⟩
  · exact (hm (mem_filter.mpr ⟨he,Or.inl h⟩)).elim
  have hb := (P.stage_spec h).1.1
  refine mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨he,h⟩⟩
  change d.s (P.site i).level < t ∧ t ≤ 1.0046*d.s (P.site i).level
  rw [← hb]
  exact ⟨band_below _ ht (mem_filter.mp he).2,
    le_of_not_gt fun hh => hm (mem_filter.mpr ⟨he,Or.inr hh⟩)⟩

def atCell (T : Labels n) (t : ℝ) {A : Shore n} (hne : A.Nonempty) :
    (edgeGraph (T ∩ P.lowPrefix t)).ConnectedComponent :=
  (edgeGraph (T ∩ P.lowPrefix t)).connectedComponentMk hne.choose

theorem prefix_cell (hT : Greedy P.priorityKey T) (ht : 0 < t)
    (hi : i ∈ active P.p t) {A : Shore n} (hA : d.Cell (P.site i).level A)
    (htouch : cutEdges A ⊆ P.touches i) : compVerts (P.atCell T t hA.nonempty) = A := by
  let a := hA.nonempty.choose
  have ha : a ∈ A := hA.nonempty.choose_spec
  ext b
  rw [mem_compVerts]
  constructor
  · intro he
    have hr : (edgeGraph (T ∩ P.lowPrefix t)).Reachable a b :=
      SimpleGraph.ConnectedComponent.exact he.symm
    by_contra hn
    obtain ⟨p⟩ := hr
    obtain ⟨e,-,hs,hd⟩ := p.exists_boundary_dart (A : Set (Fin n)) ha hn
    exact P.prefix_avoids hi (mem_inter.mp (edgeGraph_adj.mp e.adj).1).2
      (htouch (mem_cutEdges_pair.mpr (.inl ⟨hs,hd⟩)))
  · intro hb
    apply SimpleGraph.ConnectedComponent.sound
    rw [hT.prefix_reach _ (P.lowPrefix_down ht)]
    exact (hA.reach hb ha).mono (edgeGraph_mono (P.lower_prefix hi))

theorem endpoint_disjoint {u v : Fin P.m → (edgeGraph T).ConnectedComponent}
    (h₁ : ∀ i ∈ active P.p t, compVerts (u i) = P.U i)
    (h₂ : ∀ i ∈ active P.p t, compVerts (v i) = P.V i) :
    (active P.p t : Set (Fin P.m)).PairwiseDisjoint (fun i => {u i,v i} :
      Fin P.m → Finset (edgeGraph T).ConnectedComponent) := by
  have hm {i : Fin P.m} (hi : i ∈ active P.p t) {A : (edgeGraph T).ConnectedComponent}
      (h : A ∈ ({u i,v i} : Finset _)) :
      compVerts A ⊆ P.live i ∧ compVerts A ∈ (P.step i).ends := by
    rcases mem_insert.mp h with rfl | h'
    · rw [h₁ i hi]
      exact ⟨P.U_live i,mem_insert_self _ _⟩
    · rw [mem_singleton.mp h',h₂ i hi]
      exact ⟨P.V_live i,mem_insert_of_mem (mem_singleton_self _)⟩
  have aux {i j : Fin P.m} (hi : i ∈ active P.p t) (hj : j ∈ active P.p t)
      (h : i < j) : Disjoint ({u i,v i} : Finset _) {u j,v j} := by
    refine disjoint_left.mpr ?_
    intro A hA hB
    obtain ⟨w,hw⟩ := compVerts_nonempty A
    exact disjoint_left.mp (P.later_disjoint h (P.active_same hi hj) (hm hj hB).2)
      ((hm hi hA).1 hw) hw
  intro i hi j hj hne
  exact (lt_or_gt_of_ne hne).elim (aux hi hj) fun h => (aux hj hi h).symm

def below (a : Fin P.m → Sym2 (Fin n)) (t : ℝ) :=
  (active P.p t).filter fun i => c (a i) < t

private theorem purchase_nodup {a : Fin P.m → Sym2 (Fin n)}
    (ha : ∀ i, P.stage (a i) = i.val + 1) :
    (copies (P.below a t) a).Nodup ∧
    Disjoint (T ∩ P.lowPrefix t).val (copies (P.below a t) a) := by
  have hinj : Function.Injective a := by
    intro i j h
    have he := congrArg P.stage h
    rw [ha,ha] at he
    exact Fin.ext (Nat.succ.inj he)
  refine ⟨Multiset.Nodup.map hinj (P.below a t).nodup,Multiset.disjoint_left.mpr ?_⟩
  intro e he h
  obtain ⟨i,hi,rfl⟩ := mem_copies.mp h
  exact P.prefix_stage (mem_filter.mp hi).1 (mem_inter.mp he).2 (ha i)

theorem purchased {a b : Fin P.m → Sym2 (Fin n)}
    (ha : ∀ i, a i ∈ T ∧ P.stage (a i) = i.val + 1 ∧ P.kind (a i) = 0)
    (hb : ∀ i, b i ∈ T ∧ P.stage (b i) = i.val + 1 ∧ P.kind (b i) = 1) :
    (T ∩ P.lowPrefix t).val + copies (P.below a t) a + copies (P.below b t) b ≤
      T.val.filter (fun e => c e < t) := by
  obtain ⟨hna,hda⟩ := P.purchase_nodup (t := t) (T := T) (fun i => (ha i).2.1)
  obtain ⟨hnb,hdb⟩ := P.purchase_nodup (t := t) (T := T) (fun i => (hb i).2.1)
  have hab : Disjoint (copies (P.below a t) a) (copies (P.below b t) b) := by
    refine Multiset.disjoint_left.mpr ?_
    intro e he he'
    obtain ⟨i,-,rfl⟩ := mem_copies.mp he
    obtain ⟨j,-,he⟩ := mem_copies.mp he'
    have h := congrArg P.kind he
    rw [(ha i).2.2,(hb j).2.2] at h
    omega
  refine (Multiset.le_iff_subset (Multiset.nodup_add.mpr
    ⟨Multiset.nodup_add.mpr ⟨(T ∩ P.lowPrefix t).nodup,hna,hda⟩,
      hnb,Multiset.disjoint_add_left.mpr ⟨hdb,hab⟩⟩)).mpr ?_
  intro e he
  apply Multiset.mem_filter.mpr
  rw [Multiset.mem_add,Multiset.mem_add] at he
  rcases he with (he | he) | he
  · obtain ⟨hm,hl⟩ := mem_inter.mp he
    exact ⟨hm,(mem_filter.mp (mem_filter.mp hl).1).2⟩
  · obtain ⟨i,hi,rfl⟩ := mem_copies.mp he
    exact ⟨(ha i).1,(mem_filter.mp hi).2⟩
  · obtain ⟨i,hi,rfl⟩ := mem_copies.mp he
    exact ⟨(hb i).1,(mem_filter.mp hi).2⟩


/-- The threshold certificate requires exactly two types of purchases
per active site. They are disjoint by their stage and kind. -/
theorem low_forest (hT : Greedy P.priorityKey T)
    (Q : PairGeometry c x P.p) (hQ : Q.full = T.val) (hu : Q.U = P.U) (hv : Q.V = P.V)
    (a : Fin P.m → Sym2 (Fin n))
    (ha : ∀ i, Q.a i ∈ T ∧ P.stage (Q.a i) = i.val + 1 ∧ P.kind (Q.a i) = 0)
    (hb : ∀ i, a i ∈ T ∧ P.stage (a i) = i.val + 1 ∧ P.kind (a i) = 1)
    (minA : ∀ i e, P.stage e = i.val + 1 → P.kind e = 0 → c (Q.a i) ≤ c e)
    (minB : ∀ i e, P.stage e = i.val + 1 → P.kind e = 1 → c (a i) ≤ c e)
    (t : ℝ) (ht : 0 < t) : Nonempty (LowForest Q t) := by
  let u (i : Fin P.m) := P.atCell T t (P.U_cell i).nonempty
  let v (i : Fin P.m) := P.atCell T t (P.V_cell i).nonempty
  have h₁ (i : Fin P.m) (hi : i ∈ active P.p t) : compVerts (u i) = P.U i :=
    P.prefix_cell hT ht hi (P.U_cell i) subset_union_left
  have h₂ (i : Fin P.m) (hi : i ∈ active P.p t) : compVerts (v i) = P.V i :=
    P.prefix_cell hT ht hi (P.V_cell i) subset_union_right
  refine ⟨{
    R := T ∩ P.lowPrefix t
    edges := inter_subset_left.trans (subset_edgeFinset_of_isSpanningTree hT.tree)
    acyclic := isAcyclic_of_subset inter_subset_left (isAcyclic_edgeGraph_of_isSpanningTree hT.tree)
    u := u
    v := v
    first := by rw [hu]; exact h₁
    second := by rw [hv]; exact h₂
    separate := ?_
    distinct := P.endpoint_disjoint h₁ h₂
    charged := P.billing t
    cover := P.prefix_cover hT ht
    touch := ?_
    mate := P.below Q.a t
    preferred := P.below a t
    attach := a
    uv := ?_
    right := ?_
    purchased := by rw [hQ]; exact P.purchased ha hb
  }⟩
  · intro i hi he
    exact (P.avail i).adj.ne ((h₁ i hi).symm.trans ((congrArg compVerts he).trans (h₂ i hi)))
  · rw [hu,hv]
    exact fun _ _ _ he => (P.stage_spec (mem_filter.mp he).2).1.2
  · rw [hu,hv]
    intro i hi e he hU hV
    obtain ⟨hl,hs⟩ := mem_filter.mp he
    have hk : P.kind e = 0 := by rw [(P.stage_spec hs).2,kindAt,ite_eq_left hV,ite_eq_left hU]
    exact mem_filter.mpr ⟨hi,(minA i e hs hk).trans_lt (mem_filter.mp hl).2⟩
  · rw [hu,hv]
    intro i hi e he hU hV
    obtain ⟨hl,hs⟩ := mem_filter.mp he
    have hk : P.kind e = 1 := by rw [(P.stage_spec hs).2,kindAt,ite_eq_left hV,ite_eq_right hU]
    exact mem_filter.mpr ⟨hi,(minB i e hs hk).trans_lt (mem_filter.mp hl).2⟩

end Schedules
end RecursiveTSP.Price.Grid
