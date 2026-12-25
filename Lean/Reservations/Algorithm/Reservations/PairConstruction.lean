/-
Adapted from [GST26a] (`GSTmetric`), Mehrdad-Sohrabi/Metric-TSP, commit 70eaf8c0, Apache-2.0.
Section 3.2 uses UW and W–C₀ as the last two tree attachments.
A cheapest U–C₀ link is a repair alternative when the join misses the allowed set.
Adapts the tree-splitting proof from ScheduleTree.
-/
import Reservations.PairKruskal

noncomputable section
set_option maxHeartbeats 1300000
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Bands c x} {hx : x ∈ subtourLP n}
  (P : Schedules d hx) {i j : Fin P.m} {e : Sym2 (Fin n)} {T : Labels n}


/-- Labels for Section 3.2 (`Draft.tex` lines 504–509). In the manuscript's notation,
`mate` selects UW, `second` selects W–C₀ and `repair` selects the U–C₀ alternative.
The witness is a genuine tree on the underlying labelled vertices. -/
structure Realized (P : Schedules d hx) (T : Labels n) where
  plan : Incidence.Plan n P.m
  full : plan.full = T.val
  left : plan.U = P.U
  right : plan.W = P.V
  principal : plan.C = P.C
  allowed : plan.S = fun i => betweenEdges (P.U i) (P.C i)
  mate : ∀ i, P.stage (plan.a i) = i.val+1 ∧ P.kind (plan.a i) = 0 ∧
    ∀ f ∈ betweenEdges (P.U i) (P.V i), c (plan.a i) ≤ c f
  second : ∀ i, P.stage (plan.b i) = i.val+1 ∧ P.kind (plan.b i) = 1 ∧
    ∀ f ∈ betweenEdges (P.V i) (P.C i), c (plan.b i) ≤ c f
  repair : ∀ i, plan.alt i ∈ betweenEdges (P.U i) (P.C i) ∧
    c (plan.alt i) < d.s ((P.site i).level+1) ∧
    ∀ f ∈ betweenEdges (P.U i) (P.C i), c (plan.alt i) ≤ c f

theorem get_repair (i : Fin P.m) : ∃ e ∈ betweenEdges (P.U i) (P.C i),
    c e < d.s ((P.site i).level+1) ∧ ∀ f ∈ betweenEdges (P.U i) (P.C i), c e ≤ c f := by
  obtain ⟨A,ha,h⟩ := (P.avail i).touchU
  obtain ⟨e,he⟩ := h.2
  obtain ⟨hl,he⟩ := mem_inter.mp he
  have hm : e ∈ betweenEdges (P.U i) (P.C i) := by
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp hl).2
    exact mem_betweenEdges_pair.mpr (.inl ⟨hu,mem_biUnion.mpr ⟨A,ha,hv⟩⟩)
  obtain ⟨f,hf,hmin⟩ := Finset.exists_min_image _ c ⟨e,hm⟩
  exact ⟨f,hf,(hmin _ hm).trans_lt (mem_filter.mp he).2,hmin⟩

theorem link_cheap {A B : Piece n} {k : ℕ} (ha : A ⊆ P.live i) (hb : B ⊆ P.live i)
    (hA : d.Cell (P.site i).level A) (hd : Disjoint A B)
    (hs : P.stage e = i.val+1)
    (hkind : ∀ {f}, P.stage f = i.val+1 → f ∈ betweenEdges A B → P.kind f = k)
    (hmin : ∀ f, P.stage f = i.val+1 → P.kind f = k → c e ≤ c f)
    (ht : ∀ f ∈ cutEdges A, f ∈ P.touches i) :
    ∀ f ∈ betweenEdges A B, c e ≤ c f := by
  intro f hf
  by_contra! hlt
  have hu := hlt.trans (d.band_eq.mp (P.stage_spec hs).1.1).2
  have hm : f ∈ cutEdges A := by
    obtain ⟨u,h,v,h',rfl⟩ := (mem_filter.mp hf).2
    exact mem_cutEdges_pair.mpr (.inl ⟨h,disjoint_left.mp hd.symm h'⟩)
  have hsf := P.stage_witness ha hb (hA.price hd hf)
    (mem_filter.mpr ⟨cutEdges_subset_edgeFinset'' _ hm,hu⟩) hf (ht _ hm)
  exact hlt.not_ge (hmin _ hsf (hkind hsf hf))

theorem construct (hT : Greedy P.priorityKey T) : Nonempty (Realized P T) := by
  choose a ha ha' ha'' ma using P.get_mate hT
  choose b hb hb' hb'' mb using P.get_attachment hT
  choose z hz hz' mz using P.get_repair
  obtain ⟨G,hG⟩ := P.split_tree (a := a) (b := b)
    (fun i => ⟨ha i,ha' i,ha'' i⟩) (fun i => ⟨hb i,hb' i,hb'' i⟩)
  have hedge := subset_edgeFinset_of_isSpanningTree hT.tree
  have small (i : Fin P.m) (A : Piece n)
      (h : ∀ u ∈ A, ∀ v ∈ A, (edgeGraph (P.pre i)).Reachable u v) :
      Joined (before G a b i) A :=
    fun u hu v hv => P.reach_before hT hG ha' hb' (h u hu v hv)


  let Q : Incidence.Plan n P.m := {
    G := G
    a := a
    b := b
    alt := z
    U := P.U
    W := P.V
    C := P.C
    S := fun i => betweenEdges (P.U i) (P.C i)
    uv := fun i => Region.Step.disjoint_uv (P.avail i)
    uc := fun i => (P.avail i).leftC
    wc := fun i => (P.avail i).rightC
    pair := fun i => (mem_filter.mp ((P.kind_zero (ha' i)).mp (ha'' i))).2
    second := fun i => (mem_filter.mp ((P.kind_one (hb' i)).mp (hb'' i))).2
    allowed := fun _ _ he => (mem_filter.mp he).2
    cheap := hz
    earlier := fun i j h => ⟨
      fun he => P.pre_avoids (P.earlier_pre (hedge (ha i)) (ha' i) h) le_rfl rfl
        (mem_union.mpr (.inl he)),
      fun he => P.pre_avoids (P.earlier_pre (hedge (hb i)) (hb' i) h) le_rfl rfl
        (mem_union.mpr (.inl he))⟩
    parts := fun i => ⟨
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


  }
  refine ⟨⟨Q,hG,rfl,rfl,rfl,rfl,?_,?_,fun i => ⟨hz i,hz' i,mz i⟩⟩⟩
  · intro i
    exact ⟨ha' i,ha'' i,P.link_cheap (P.U_live i) (P.V_live i)
      (P.U_cell i) (Region.Step.disjoint_uv (P.avail i)) (ha' i)
      (fun hs => (P.kind_zero hs).mpr) (ma i) (fun _ h => mem_union.mpr (.inl h))⟩
  · intro i
    exact ⟨hb' i,hb'' i,P.link_cheap (P.V_live i) ((P.C_sub i).trans (P.rest_sub i))
      (P.V_cell i) (P.avail i).rightC (hb' i)
      (fun hs => (P.kind_one hs).mpr) (mb i) (fun _ h => mem_union.mpr (.inr h))⟩

def trial (i : Fin P.m) := (P.step i).trial x

variable {P} (Q : Realized P T)

theorem Realized.rate (i : Fin P.m) : Q.plan.rate x i = (P.trial i).z := by
  rw [Incidence.Plan.rate,Q.left,Q.allowed]
  have hs : betweenEdges (P.U i) (P.C i) ⊆ cutEdges (P.U i) := by
    intro e he
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    exact mem_cutEdges_pair.mpr (.inl ⟨hu,disjoint_left.mp (P.avail i).leftC.symm hv⟩)
  rw [sum_sdiff_eq_sub hs,sum_betweenEdges x (show Disjoint (P.U i) (P.C i) from (P.avail i).leftC)]
  change 1 - (cutSum x (P.U i) - pairSum x (P.U i) (P.C i)) =
    (Incidence.attempt x (P.U i) (P.V i) (P.C i)).z
  unfold Incidence.Trial.z Incidence.attempt Incidence.outsideMass
  dsimp
  ring

theorem Realized.tour (hn : 3 ≤ n) (hc : IsMetric c) (w : Vec n) (hw : ∀ e, c e ≤ w e) :
    TourAt c (cost w T.val + lpCost c x / 2 -
      ∑ i, Incidence.both (P.trial i).z (w (Q.plan.alt i)) (w (Q.plan.a i)) (w (Q.plan.b i))) := by
  have h := Q.plan.tour hn hc hx w hw
  simp_rw [Q.full,Q.rate] at h
  exact h

theorem scheduled_tour (d : Bands c x) (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (w : Vec n) (hw : ∀ e, c e ≤ w e) :
    let P := make d hx
    (∀ R, (P.localPlan R).Full) ∧
    ∃ T, Greedy P.priorityKey T ∧ ∃ Q : Realized P T,
      TourAt c (cost w T.val + lpCost c x / 2 -
        ∑ i, Incidence.both (P.trial i).z (w (Q.plan.alt i)) (w (Q.plan.a i)) (w (Q.plan.b i))) := by
  let P := make d hx
  obtain ⟨T,hT⟩ := exists_greedy (by omega : 1 ≤ n) P.priorityKey
  obtain ⟨A⟩ := P.construct hT
  exact ⟨make_full d hx,T,hT,A,A.tour hn hc w hw⟩

end Reservations.Bands.Schedules
