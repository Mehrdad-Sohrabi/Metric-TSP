import Reservations.PairPrefix
import Reservations.PathRankGreedy

/-! Dynamic omission of nonprincipal attachments. Inside each band,
first add the links representing active connectors, then replay each
stage of the original tree, taking the two principal labels first.
Omit precisely those other links no longer needed for connectivity. -/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i j : Fin L.m} {e : Label n}
  {A B : Finset (Fin L.m)} {ext : Fin L.m → Label n}
  {u v : Fin n}

def cables (L : d.Schedules hx) (A : Finset (Fin L.m)) (ext : Fin L.m → Label n) (j : ℤ) :=
  (A.filter fun k => (L.site k).level = j).image ext

def CablesValid (L : d.Schedules hx) (A : Finset (Fin L.m)) (ext : Fin L.m → Label n) : Prop :=
  ∀ k ∈ A, ext k ∈ insideEdges (L.C k) ∧
    ∀ i, (L.site i).level = (L.site k).level → ext k ∉ L.touches i

theorem CablesValid.subset (valid : L.CablesValid A ext) (j : ℤ) :
    L.cables A ext j ⊆ TSPGap.edgeFinset n := by
  intro e h
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  exact mem_filter.mpr ⟨mem_univ _,(mem_insideEdges.mp (valid k (mem_filter.mp hk).1).1).1⟩

theorem CablesValid.misses (valid : L.CablesValid A ext)
    (h : e ∈ L.cables A ext (L.site i).level) : e ∉ L.touches i := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp h
  exact (valid k (mem_filter.mp hk).1).2 i (mem_filter.mp hk).2.symm

namespace Realized

private theorem priority_exists (F D P : Labels n) :
    ∃ Q ⊆ D, F ∪ D ⊆ TSPGap.edgeFinset n →
      (edgeGraph (F ∪ Q)).Reachable = (edgeGraph (F ∪ D)).Reachable ∧
      (Disjoint F D → (Q.card:ℝ) = Paths.Graphic.rank F D) ∧
      (P ⊆ D → (edgeGraph (F ∪ (Q ∩ P))).Reachable = (edgeGraph (F ∪ P)).Reachable) := by
  by_cases h : F ∪ D ⊆ TSPGap.edgeFinset n
  · obtain ⟨K,hK⟩ := Paths.Graphic.greedy (H:=F) (B:=D) h Subset.rfl Subset.rfl
      (fun e => if e ∈ P then 1 else 0)
    have aux (U : Labels n) (hs : spans K (F ∪ U)) :
        (edgeGraph (F ∪ (K ∩ U))).Reachable = (edgeGraph (F ∪ U)).Reachable := by
      have sub : K ∩ (F ∪ U) ⊆ F ∪ (K ∩ U) := by
        rw [inter_union_distrib_left]
        exact union_subset_union inter_subset_right Subset.rfl
      funext a b
      apply propext
      constructor
      · exact fun h => h.mono (edgeGraph_mono (union_subset_union Subset.rfl inter_subset_right))
      intro h
      rw [← show (edgeGraph (K ∩ (F ∪ U))).Reachable = _ from hs] at h
      exact h.mono (edgeGraph_mono sub)
    refine ⟨K ∩ D,inter_subset_right,fun _ => ⟨aux _ hK.all,
      fun d => hK.toForest.relative h subset_union_left subset_union_right hK.pre hK.all d,?_⟩⟩
    intro hp
    have eq : above D (fun e => if e ∈ P then 1 else 0) 1 = D ∩ P := by
      ext e
      by_cases he : e ∈ P <;> norm_num [above,he]
    have ha := hK.level 1
    rw [eq,inter_eq_right.mpr hp] at ha
    rw [inter_assoc,inter_eq_right.mpr hp]
    exact aux P ha
  exact ⟨∅,empty_subset _,fun h' => (h h').elim⟩

private def takePriority (F D P : Labels n) : Labels n :=
  Classical.choose (priority_exists F D P)

private theorem unique_required {F G : Labels n} {S : Piece n}
    (h : (edgeGraph F).Reachable = (edgeGraph G).Reachable)
    (he : e ∈ G) (hc : e ∈ cutEdges S)
    (one : ∀ f ∈ F, f ∈ cutEdges S → f = e) : e ∈ F := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_cutEdges_iff''.mp hc
  have r : (edgeGraph F).Reachable a b := by
    rw [h]
    exact (edgeGraph_adj.mpr ⟨he,fun e => mem_compl.mp hb (e ▸ ha)⟩).reachable
  obtain ⟨p⟩ := r
  obtain ⟨d,_,hd,ht⟩ := p.exists_boundary_dart (S : Set (Fin n)) ha (mem_compl.mp hb)
  have hmem := (edgeGraph_adj.mp d.adj).1
  exact (one _ hmem (mem_cutEdges_pair.mpr (.inl ⟨hd,ht⟩))) ▸ hmem

def secondary (W : Realized L T) (i : Fin L.m) :=
  W.plan.G.toFinset.filter fun e => L.stage e = i.val+1

def entireStage (L : d.Schedules hx) (T : Labels n) (i : Fin L.m) :=
  T.filter fun e => L.stage e = i.val+1

def contracted (L : d.Schedules hx) (T : Labels n)
    (A : Finset (Fin L.m)) (ext : Fin L.m → Label n) (i : Fin L.m) :=
  T ∩ L.pre i ∪ L.cables (A.filter fun k => i < k) ext (L.site i).level

def shed (W : Realized L T) (A : Finset (Fin L.m)) (ext : Fin L.m → Label n)
    (i : Fin L.m) : Labels n :=
  W.secondary i ∩ (entireStage L T i \
    takePriority (contracted L T A ext i) (entireStage L T i) {W.plan.a i,W.plan.b i})

variable (W : Realized L T)
theorem shed_sub (A : Finset (Fin L.m)) (ext : Fin L.m → Label n) (i : Fin L.m) :
    W.shed A ext i ⊆ W.secondary i := inter_subset_left

theorem shed_stable (ext : Fin L.m → Label n)
    (agree : ∀ j, i < j → (j ∈ A ↔ j ∈ B)) :
    W.shed A ext i = W.shed B ext i := by
  have eq : (A.filter fun k => i < k) = B.filter (fun k => i < k) := by
    ext k
    by_cases h : i < k
    · simp [h,agree k h]
    simp [h]
  rw [shed,shed,contracted,contracted,eq]

include W in
theorem entire_stage_eq (i : Fin L.m) :
    entireStage L T i = {W.plan.a i,W.plan.b i} ∪ W.secondary i := by
  ext e
  rw [entireStage,mem_filter]
  change (e ∈ T.val ∧ L.stage e = i.val+1) ↔ _
  rw [← W.full,Incidence.Plan.full]
  simp only [Multiset.mem_add,secondary,mem_union,mem_filter,Multiset.mem_toFinset,
    mem_insert,mem_singleton]
  constructor
  · rintro ⟨(h|h)|h,st⟩
    · exact .inr ⟨h,st⟩
    · obtain ⟨k,_,rfl⟩ := mem_copies.mp h
      have eq : k = i := Fin.ext (Nat.succ.inj ((W.mate k).1.symm.trans st))
      exact .inl (.inl (congrArg _ eq))
    obtain ⟨k,_,rfl⟩ := mem_copies.mp h
    have eq : k = i := Fin.ext (Nat.succ.inj ((W.second k).1.symm.trans st))
    exact .inl (.inr (congrArg _ eq))
  rintro ((rfl | rfl)|⟨h,st⟩)
  · exact ⟨.inl (.inr (mem_copies.mpr ⟨_,mem_univ _,rfl⟩)),(W.mate i).1⟩
  · exact ⟨.inr (mem_copies.mpr ⟨_,mem_univ _,rfl⟩),(W.second i).1⟩
  exact ⟨.inl (.inl h),st⟩


theorem stage_touches (h : e ∈ entireStage L T i) : e ∈ L.touches i :=
  (L.stage_spec (mem_filter.mp h).2).1.2

theorem stage_apart (h : e ∈ entireStage L T i) : e ∉ L.pre i :=
  fun hp => L.pre_avoids hp le_rfl rfl (stage_touches h)

theorem stage_sub (i : Fin L.m) : entireStage L T i ⊆ TSPGap.edgeFinset n := by
  intro e h
  exact (mem_union.mp (stage_touches h)).elim
    (fun h => cutEdges_subset_edgeFinset'' _ h) (fun h => cutEdges_subset_edgeFinset'' _ h)

theorem contracted_misses (valid : L.CablesValid A ext)
    (h : e ∈ contracted L T A ext i) : e ∉ L.touches i := by
  rcases mem_union.mp h with h|h
  · exact L.pre_avoids (mem_inter.mp h).2 le_rfl rfl
  have high : L.CablesValid (A.filter fun k => i < k) ext := fun k hk =>
    valid k (mem_filter.mp hk).1
  exact high.misses h

theorem prior_kept (valid : L.CablesValid A ext) (i : Fin L.m) :
    let F := contracted L T A ext i
    let D := entireStage L T i
    (edgeGraph (F ∪ (D \ W.shed A ext i))).Reachable = (edgeGraph (F ∪ D)).Reachable ∧
      ((D \ W.shed A ext i).card:ℝ) = Paths.Graphic.rank F D := by
  intro F D
  let P : Labels n := {W.plan.a i,W.plan.b i}
  let Q := takePriority F D P
  have high : L.CablesValid (A.filter fun k => i < k) ext := fun k hk =>
    valid k (mem_filter.mp hk).1
  have hf : F ∪ D ⊆ TSPGap.edgeFinset n :=
    union_subset (union_subset (inter_subset_right.trans (filter_subset _ _))
      (high.subset _)) (stage_sub _)
  have hs : Q ⊆ D := (Classical.choose_spec (priority_exists F D P)).1
  have hd : Disjoint F D := disjoint_left.mpr fun _ h h' =>
    contracted_misses valid h (stage_touches h')
  have parts : D = P ∪ W.secondary i := W.entire_stage_eq i
  obtain ⟨reach,count,marked⟩ := (Classical.choose_spec (priority_exists F D P)).2 hf
  have hmark : (edgeGraph (F ∪ (Q ∩ P))).Reachable = (edgeGraph (F ∪ P)).Reachable :=
    marked (by rw [parts]; exact subset_union_left)
  have pair : P ⊆ Q := by
    intro e he
    have clear (f) (hf : f ∈ F) := contracted_misses valid hf
    have a := L.kind_zero_cut (W.mate i).1 (W.mate i).2.1
    have b : W.plan.b i ∉ cutEdges (L.U i) := by
      rw [←W.left]
      exact W.plan.away i
    have sep : W.plan.b i ∈ cutEdges (L.U i ∪ L.V i) := by
      obtain ⟨w,hw,z,hz,eq⟩ := W.plan.second i
      rw [W.right] at hw
      rw [W.principal] at hz
      rw [eq]
      exact mem_cutEdges_pair.mpr (.inl ⟨mem_union_right _ hw,fun h =>
        (mem_union.mp h).elim (fun hu => disjoint_left.mp (L.avail i).leftC hu hz)
          (fun hv => disjoint_left.mp (L.avail i).rightC hv hz)⟩)
    have nsep (f) (hf : f ∈ F) : f ∉ cutEdges (L.U i ∪ L.V i) := by
      intro h
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_cutEdges_iff''.mp h
      apply clear _ hf
      rcases mem_union.mp ha with hu|hv
      · exact mem_union_left _ (mem_cutEdges_pair.mpr (.inl
          ⟨hu,fun hb' => mem_compl.mp hb (mem_union_left _ hb')⟩))
      exact mem_union_right _ (mem_cutEdges_pair.mpr (.inl
        ⟨hv,fun hb' => mem_compl.mp hb (mem_union_right _ hb')⟩))
    have p : e ∈ F ∪ P := mem_union_right _ he
    have hit : e ∈ F ∪ (Q ∩ P) := by
      rcases mem_insert.mp he with rfl|h
      · apply unique_required hmark p a.1
        intro f hf hc
        rcases mem_union.mp hf with h|h
        · exact (clear _ h (mem_union_left _ hc)).elim
        exact (mem_insert.mp (mem_inter.mp h).2).resolve_right (fun eq =>
          b (mem_singleton.mp eq ▸ hc))
      rw [mem_singleton] at h
      subst e
      apply unique_required hmark p sep
      intro f hf hc
      rcases mem_union.mp hf with h|h
      · exact (nsep _ h hc).elim
      exact mem_singleton.mp ((mem_insert.mp (mem_inter.mp h).2).resolve_left
        (fun eq => a.2.2 (eq ▸ hc)))
    exact (mem_inter.mp ((mem_union.mp hit).resolve_left fun h =>
      disjoint_left.mp hd h (parts.symm ▸ mem_union_left _ he))).1
  have eq : D \ W.shed A ext i = Q := by
    ext e
    constructor
    · intro h
      obtain ⟨he,no⟩ := mem_sdiff.mp h
      rcases mem_union.mp (show e ∈ P ∪ W.secondary i by rwa [←parts]) with p|s
      · exact pair p
      exact by_contra fun h => no (mem_inter.mpr ⟨s,mem_sdiff.mpr ⟨he,h⟩⟩)
    intro h
    exact mem_sdiff.mpr ⟨hs h,fun h' => (mem_sdiff.mp (mem_inter.mp h').2).2 h⟩
  rw [eq]
  exact ⟨reach,count hd⟩

theorem shed_replay (valid : L.CablesValid A ext) (h : s(u,v) ∈ W.shed A ext i) :
    (edgeGraph (T ∩ L.pre i ∪ L.cables A ext (L.site i).level ∪ {W.plan.a i,W.plan.b i} ∪
      (W.secondary i \ W.shed A ext i))).Reachable u v := by
  have sub : contracted L T A ext i ∪ (entireStage L T i \ W.shed A ext i) ⊆
      T ∩ L.pre i ∪ L.cables A ext (L.site i).level ∪ {W.plan.a i,W.plan.b i} ∪
        (W.secondary i \ W.shed A ext i) := by
    intro e he
    rcases mem_union.mp he with x|x
    · refine mem_union_left _ (mem_union_left _ ?_)
      exact (mem_union.mp x).elim (mem_union_left _) (fun y => mem_union_right _
        (image_mono ext (filter_subset_filter _ (filter_subset _ _)) y))
    rw [W.entire_stage_eq] at x
    rcases mem_union.mp (mem_sdiff.mp x).1 with p|s
    · exact mem_union_left _ (mem_union_right _ p)
    exact mem_union_right _ (mem_sdiff.mpr ⟨s,(mem_sdiff.mp x).2⟩)
  have he := (mem_sdiff.mp (mem_inter.mp h).2).1
  have path : (edgeGraph (contracted L T A ext i ∪ (entireStage L T i \ W.shed A ext i))).Reachable u v := by
    rw [(W.prior_kept valid i).1]
    exact (edgeGraph_adj.mpr ⟨mem_union_right _ he,
      mt Sym2.mk_isDiag_iff.mpr (mem_filter.mp (stage_sub i he)).2⟩).reachable
  exact path.mono (edgeGraph_mono sub)

end Realized
end Reservations.Bands.Schedules
