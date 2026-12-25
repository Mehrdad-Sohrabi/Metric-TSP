import Reservations.JoinedMerge
import Reservations.ChildTree
import Reservations.LaminarCells

/-!
# Every band cell is joined

Let a cell of the bands have at least two cities. Take a costliest edge
of the Kruskal tree inside it. If its cost is zero, the cell is a
zero-cost component and its cities are merged along its zero-cost Kruskal
edges. Otherwise the cell splits one level below that edge, it is the upper
cell of a region, and its children, which are smaller cells, are merged
along the child tree of that region. So an offer whose child-tree adjacencies
and zero-cost adjacencies link their two sides joins every cell. This gives
`Diagram.internal` and `Diagram.original` for the threshold diagram.
-/
noncomputable section
namespace Reservations.Bands
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Purchase Purchase.Offer Laminar
set_option maxHeartbeats 3000000

variable {n : ℕ} {c x : Vec n} {D : Bands c x} {T : Finset (Label n)}

/-- The Kruskal edges inside a cell connect it. -/
theorem walk_inside {i : ℤ} {A : Finset (Fin n)} (ha : D.Cell i A) {u w : Fin n} (hu : u ∈ A)
    (h : Relation.ReflTransGen (edgeGraph (T ∩ D.F i)).Adj u w) :
    ∃ hw : w ∈ A, Relation.ReflTransGen
      (fun a b : {v // v ∈ A} => s(a.val,b.val) ∈ (T ∩ D.F i) ∩ insideEdges A) ⟨u,hu⟩ ⟨w,hw⟩ := by
  induction h with
  | refl => exact ⟨hu,.refl⟩
  | @tail w' w'' _ step ih =>
    obtain ⟨hw',ih'⟩ := ih
    obtain ⟨he,hne⟩ := edgeGraph_adj.mp step
    have hF : (edgeGraph (D.F i)).Adj w' w'' := edgeGraph_adj.mpr ⟨(mem_inter.mp he).2,hne⟩
    have hw'' : w'' ∈ A := ha.absorb hw' hF.reachable
    refine ⟨hw'',ih'.tail ?_⟩
    refine mem_inter.mpr ⟨he,mem_insideEdges.mpr ⟨fun hd => hne (Sym2.mk_isDiag_iff.mp hd),?_⟩⟩
    intro v hv
    rcases Sym2.mem_iff.mp hv with rfl|rfl
    · exact hw'
    · exact hw''

theorem cell_kruskal_reach (hT : IsKruskal (-c) T) {i : ℤ} {A : Finset (Fin n)}
    (ha : D.Cell i A) {u w : Fin n} (hu : u ∈ A) (hw : w ∈ A) :
    Relation.ReflTransGen (fun a b : {v // v ∈ A} => s(a.val,b.val) ∈ (T ∩ D.F i) ∩ insideEdges A)
      ⟨u,hu⟩ ⟨w,hw⟩ := by
  have h := ha.reach hu hw
  change (edgeGraph (low c (D.s i))).Reachable u w at h
  rw [← low_reach hT] at h
  obtain ⟨_,p⟩ := walk_inside (T := T) ha hu ((SimpleGraph.reachable_iff_reflTransGen _ _).mp h)
  exact p

/-- Kruskal edges inside a cell are cheaper than its level. -/
theorem inside_cheap (hT : IsKruskal (-c) T) {i : ℤ} {A : Finset (Fin n)} (ha : D.Cell i A)
    {e : Label n} (he : e ∈ T) (hin : e ∈ insideEdges A) : c e < D.s i := by
  induction e using Sym2.ind with
  | _ u v =>
    by_contra! hle
    apply mst_separates hT he hle
    have hu := (mem_insideEdges.mp hin).2 u (Sym2.mem_mk_left u v)
    have hv := (mem_insideEdges.mp hin).2 v (Sym2.mem_mk_right u v)
    exact ha.reach hu hv

variable {I P C : Type} (F : Offer n I P C)

theorem lift_coe_singleton (v : Fin n) :
    (↑(Family.lift ({v} : Finset (Fin n))) : Set (Cities n)) = {v.castSucc} := by
  ext y
  simp [Family.lift]

/-- Every band cell is joined by an offer whose child-tree and zero-cost adjacencies link
their sides. -/
theorem joined_cell (Ct : Grid.ChildTrees D) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (paid : ∀ (R : D.Region) (e : ↥(Ct.tree R)), ∃ k, F.Links k
      ↑(Family.lift (R.kid (Ct.ends R e).1)) ↑(Family.lift (R.kid (Ct.ends R e).2)))
    (free : ∀ u v : Fin n, s(u,v) ∈ T → c s(u,v) = 0 → u ≠ v →
      ∃ k, F.Links k ↑(Family.lift {u}) ↑(Family.lift {v}))
    {i : ℤ} {A : Finset (Fin n)} (ha : D.Cell i A) : F.Joined ↑(Family.lift A) := by
  suffices h : ∀ m, ∀ (i : ℤ) (A : Finset (Fin n)), D.Cell i A → A.card = m →
      F.Joined ↑(Family.lift A) from h _ i A ha rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i A ha hm
  obtain ⟨u₀,hu₀⟩ := ha.nonempty
  by_cases h1 : A.card ≤ 1
  · have hA : A = {u₀} := by
      apply eq_singleton_iff_unique_mem.mpr ⟨hu₀,fun w hw => ?_⟩
      exact card_le_one.mp h1 w hw u₀ hu₀
    subst hA
    rw [lift_coe_singleton]
    exact .singleton _
  set S := (T ∩ D.F i) ∩ insideEdges A with hS
  have hcard : S.card + 1 = A.card := ha.tree_card hT
  have hSne : S.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨e₀,he₀,hmax⟩ := S.exists_max_image c hSne
  obtain ⟨heT,heF⟩ := mem_inter.mp (mem_inter.mp he₀).1
  have heIn := (mem_inter.mp he₀).2
  rcases (hc.nonneg e₀).lt_or_eq with hpos|hzero
  · -- the cell splits one level below its costliest Kruskal edge
    obtain ⟨lo,hi⟩ := D.index_spec e₀ hpos
    set j := D.index e₀
    induction e₀ using Sym2.ind with
    | _ u₁ v₁ =>
    have hu₁ := (mem_insideEdges.mp heIn).2 u₁ (Sym2.mem_mk_left u₁ v₁)
    have hv₁ := (mem_insideEdges.mp heIn).2 v₁ (Sym2.mem_mk_right u₁ v₁)
    have hji : j < i := by
      by_contra! h
      have := D.monotone h
      linarith [(mem_filter.mp heF).2]
    -- the cell is a cell one level above the split
    let Cu := (edgeGraph (D.F (j+1))).connectedComponentMk u₁
    have hP : D.Cell (j+1) (compVerts Cu) := ⟨Cu,rfl⟩
    have hPA : compVerts Cu = A := by
      apply Subset.antisymm
      · exact hP.mono ha (by omega) (mem_compVerts.mpr rfl) hu₁
      · intro w hw
        have p := cell_kruskal_reach hT ha hu₁ hw
        have reach : (edgeGraph (D.F (j+1))).Reachable u₁ w := by
          suffices ∀ y : {v // v ∈ A}, Relation.ReflTransGen
              (fun a b : {v // v ∈ A} => s(a.val,b.val) ∈ S) ⟨u₁,hu₁⟩ y →
              (edgeGraph (D.F (j+1))).Reachable u₁ y.val from this _ p
          intro y q
          induction q with
          | refl => rfl
          | @tail a b _ step ih =>
            refine ih.trans (SimpleGraph.Adj.reachable (edgeGraph_adj.mpr ⟨?_,?_⟩))
            · have hm' := hmax _ step
              have hE : s(a.val,b.val) ∈ edgeFinset n :=
                mem_filter.mpr ⟨mem_univ _,(mem_insideEdges.mp (mem_inter.mp step).2).1⟩
              exact mem_filter.mpr ⟨hE,hm'.trans_lt hi⟩
            · intro e
              exact (mem_insideEdges.mp (mem_inter.mp step).2).1 (Sym2.mk_isDiag_iff.mpr e)
        exact mem_compVerts.mpr (SimpleGraph.ConnectedComponent.sound reach.symm)
    rw [hPA] at hP
    -- the cell of `u₁` one level lower misses `v₁`
    let Cl := (edgeGraph (D.F j)).connectedComponentMk u₁
    have hU : D.Cell j (compVerts Cl) := ⟨Cl,rfl⟩
    have hUA : compVerts Cl ⊂ A := by
      refine ⟨hU.mono ha hji.le (mem_compVerts.mpr rfl) hu₁,fun h => ?_⟩
      have hv := h hv₁
      exact mst_separates hT heT lo (hU.reach (mem_compVerts.mpr rfl) hv)
    let R : D.Region := ⟨j,A,hP,⟨_,hU,hUA⟩⟩
    -- the children are smaller cells
    have small : ∀ K ∈ R.children, F.Joined ↑(Family.lift K) := by
      intro K hK
      obtain ⟨hKc,hKA⟩ := R.mem_children.mp hK
      have lt : K.card < m := by
        rw [← hm]
        refine card_lt_card ⟨hKA,fun h => ?_⟩
        have two := R.two_children
        obtain ⟨K',hK',ne⟩ := Finset.exists_mem_ne (by omega : 1 < R.children.card) K
        obtain ⟨w,hw⟩ := (R.mem_children.mp hK').1.nonempty
        have hwA := (R.mem_children.mp hK').2 hw
        exact disjoint_left.mp (R.children_disjoint hK hK' ne.symm) (h hwA) hw
      exact ih _ lt j K hKc rfl
    have union : (⋃ k : Fin R.children.card, (↑(Family.lift (R.kid k)) : Set (Cities n))) =
        ↑(Family.lift A) := by
      ext y
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨k,hy⟩
        obtain ⟨v,hv,rfl⟩ := Family.mem_lift.mp (Finset.mem_coe.mp hy)
        exact Finset.mem_coe.mpr
          (Family.mem_lift.mpr ⟨v,(R.mem_children.mp (R.kid_mem k)).2 hv,rfl⟩)
      · intro hy
        obtain ⟨v,hv,rfl⟩ := Family.mem_lift.mp (Finset.mem_coe.mp hy)
        have hv' : v ∈ R.P := hv
        rw [← R.child_vertices] at hv'
        obtain ⟨K,hK,hvK⟩ := mem_biUnion.mp hv'
        obtain ⟨k,rfl⟩ := R.kid_onto hK
        exact ⟨k,Finset.mem_coe.mpr (Family.mem_lift.mpr ⟨v,hvK,rfl⟩)⟩
    rw [← union]
    let a₀ : Fin R.children.card := ⟨0,by have := R.two_children; omega⟩
    refine joined_iUnion _ (fun k => small _ (R.kid_mem k))
      (fun a b => s(a,b) ∈ Ct.tree R) ?_ a₀ ?_
    · intro a b hab
      obtain ⟨k,hk⟩ := paid R ⟨s(a,b),hab⟩
      have ends := Ct.ends_mk R ⟨s(a,b),hab⟩
      simp only at ends
      rcases Sym2.eq_iff.mp ends with ⟨e1,e2⟩|⟨e1,e2⟩
      · rw [e1,e2] at hk
        exact ⟨k,hk⟩
      · rw [e1,e2] at hk
        exact ⟨k,hk.symm⟩
    · intro b
      have r : (edgeGraph (Ct.tree R)).Reachable a₀ b := by
        rw [(Ct.forest R).reach]
        exact R.full_reach a₀ b
      refine Relation.ReflTransGen.mono ?_ _ _ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp r)
      intro p q h
      exact Or.inl (edgeGraph_adj.mp h).1
  · -- a zero-cost component: merge its cities along its zero-cost Kruskal edges
    have zero : ∀ e ∈ S, c e = 0 := fun e he =>
      le_antisymm ((hmax e he).trans hzero.symm.le) (hc.nonneg e)
    have union : (⋃ k : {v // v ∈ A}, (↑(Family.lift ({k.val} : Finset (Fin n))) :
        Set (Cities n))) = ↑(Family.lift A) := by
      ext y
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨⟨v,hv⟩,hy⟩
        obtain ⟨w,hw,rfl⟩ := Family.mem_lift.mp (Finset.mem_coe.mp hy)
        rw [mem_singleton.mp hw]
        exact Finset.mem_coe.mpr (Family.mem_lift.mpr ⟨v,hv,rfl⟩)
      · intro hy
        obtain ⟨v,hv,rfl⟩ := Family.mem_lift.mp (Finset.mem_coe.mp hy)
        exact ⟨⟨v,hv⟩,Finset.mem_coe.mpr (Family.mem_lift.mpr ⟨v,mem_singleton_self v,rfl⟩)⟩
    rw [← union]
    refine joined_iUnion _ (fun k => by rw [lift_coe_singleton]; exact .singleton _)
      (fun a b => s(a.val,b.val) ∈ S) ?_ ⟨u₀,hu₀⟩ ?_
    · intro a b hab
      have hz := zero _ hab
      have hT' := (mem_inter.mp (mem_inter.mp hab).1).1
      have hne : a.val ≠ b.val := fun e =>
        (mem_insideEdges.mp (mem_inter.mp hab).2).1 (Sym2.mk_isDiag_iff.mpr e)
      exact free _ _ hT' hz hne
    · intro b
      exact Relation.ReflTransGen.mono (fun p q h => Or.inl h) _ _
        (cell_kruskal_reach hT ha hu₀ b.2)

end Reservations.Bands
