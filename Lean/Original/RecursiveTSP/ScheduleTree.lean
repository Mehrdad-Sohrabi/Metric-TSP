import RecursiveTSP.SiteLinks
import RecursiveTSP.OrderedLowForest

/-!
# The recursive tree from the actual schedules

The same greedy tree supplies the parity choices and every threshold
certificate. The construction accepts every subtour point and every shift.
-/

noncomputable section
namespace RecursiveTSP.Price.Grid.Schedules
open TSPGap Finset Classical Pricing

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {hx : x ∈ subtourLP n}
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

theorem construct (hT : Greedy P.priorityKey T) :
    Nonempty (ForestPlan c x P.p) := by
  choose a ha ha' ha'' ma using P.get_mate hT
  choose b hb hb' hb'' lb using P.get_attachment hT
  choose z hz hz' hz'' mz using P.get_preferred hT
  obtain ⟨G,hG⟩ := P.split_tree (a := a) (b := b)
    (fun i => ⟨ha i,ha' i,ha'' i⟩) (fun i => ⟨hb i,hb' i,hb'' i⟩)
  have hedge := subset_edgeFinset_of_isSpanningTree hT.tree
  have small (i : Fin P.m) (A : Shore n)
      (h : ∀ u ∈ A, ∀ v ∈ A, (edgeGraph (P.pre i)).Reachable u v) :
      Joined (before G a b i) A :=
    fun u hu v hv => P.reach_before hT hG ha' hb' (h u hu v hv)
  let Q : PairGeometry c x P.p := {
    G := G
    a := a
    b := b
    U := P.U
    V := P.V
    C₀ := P.C
    B := fun i => (P.step i).forbidden
    uv := fun i => Region.Step.disjoint_uv (P.avail i)
    uc := fun i => (P.avail i).leftC
    vc := fun i => (P.avail i).rightC
    linkA := fun i => (mem_filter.mp ((P.kind_zero (ha' i)).mp (ha'' i))).2
    linkB := fun i => (mem_filter.mp (lb i)).2
    allowed := fun i e he h =>
      (mem_filter.mp (show e ∈ betweenEdges (P.U i) (P.C i) by
        by_contra hh
        exact h (mem_sdiff.mpr ⟨he,hh⟩))).2
    earlier := fun i j h => ⟨
      fun he => P.pre_avoids (P.earlier_pre (hedge (ha i)) (ha' i) h) le_rfl rfl
        (mem_union.mpr (.inl he)),
      fun he => P.pre_avoids (P.earlier_pre (hedge (hb i)) (hb' i) h) le_rfl rfl
        (mem_union.mpr (.inl he))⟩
    pieces := fun i => ⟨
      small i _ (fun _ hu _ hv => ((P.U_cell i).reach hu hv).mono (edgeGraph_mono (P.lower_pre i))),
      small i _ (fun _ hu _ hv => ((P.V_cell i).reach hu hv).mono (edgeGraph_mono (P.lower_pre i))),
      small i _ (fun _ hu _ hv => P.pre_reach_C hu hv)⟩
    loopless := by
      intro e he
      have h : e ∈ T.val := by
        rw [← hG]
        exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl he)))
      exact hT.tree.1 e h
    connected := by rw [hG]; exact hT.tree.2.2
    floorA := fun i => (d.band_eq.mp (P.stage_spec (ha' i)).1.1).1
    floorB := fun i => (d.band_eq.mp (P.stage_spec (hb' i)).1.1).1
    mass := fun i => (P.avail i).mass_eq.le
  }
  have hQ : Q.full = T.val := hG
  refine ⟨⟨Q,?_,?_,?_,P.low_forest hT Q hQ rfl rfl z (fun i => ⟨ha i,ha' i,ha'' i⟩)
    (fun i => ⟨hz i,hz' i,hz'' i⟩) ma mz⟩⟩
  · rw [hQ,← Finset.card_def]
    have hh := hT.tree.2.1
    have hn := Fin.pos (Classical.choice hT.tree.2.2.nonempty)
    omega
  · intro i
    change (cutSum x (P.U i) - 2) + (cutSum x (P.V i) - 2) =
      cutSum x (P.U i) + cutSum x (P.V i) - 4
    ring
  · intro i
    exact congrArg (fun L => ∑ e ∈ L, x e) (P.avail i).between_eq

def forestPlan (hn : 3 ≤ n) : ForestPlan c x P.p :=
  (P.construct (exists_greedy (by omega : 1 ≤ n) P.priorityKey).choose_spec).some

/-- The recursive deletion bound (12) on any unnormalized instance. -/
theorem tour (hn : 3 ≤ n) (hc : IsMetric c) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ 3 / 2 * lpCost c x - ∑ i, (P.p i).gain :=
  (P.forestPlan hn).tour hn hc hx

end RecursiveTSP.Price.Grid.Schedules
