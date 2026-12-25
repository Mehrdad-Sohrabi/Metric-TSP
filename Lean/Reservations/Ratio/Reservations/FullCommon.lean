import Reservations.FullVirtual

/-!
# The full threshold diagram on the common links

The links of the threshold offer are those of `ChildTrees.fullPrescription`, so the offer is
indexed by `Fin a.count` for the common links `a` of the full prescription. This file proves
the structural hypotheses of `Diagram.OnFlows.of_prices` for the full threshold diagram:
`size`, `off`, `good`, `all` and `tree`, together with `Nested` and `Virtual` from
`FullVirtual`.

`tree` is the original merger tree `Original F.buy a.least Set.univ`. It is built as in
`joined_cell`: every band cell is the union of its children merged along its child tree, or of
its cities merged along its zero-cost Kruskal edges. The cheapest label of each link and all its
primary labels join the two sides of the link.

`fullFlows` is `OnFlows.of_prices` for this diagram. What remains are the pool, the signed input
`ProjAt`, the unit prices and the scalar inequality.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover
open scoped Classical
set_option maxHeartbeats 4000000

section Merge
variable {n : ℕ} {I C : Type}

/-- A link whose cheapest label and all of whose primary labels join two sets of cities. -/
def OLinks (buy : C → Buy n I) (least : I → Edge n) (i : I) (X Y : Set (Fin n)) : Prop :=
  Joins (least i) X Y ∧ ∀ j t e, buy j = .primary (i,t) e → Joins e X Y

theorem joins_mono {e : Edge n} {X Y X' Y' : Set (Fin n)} (h : Joins e X Y) (hX : X ⊆ X')
    (hY : Y ⊆ Y') : Joins e X' Y' := by
  obtain ⟨u,hu,v,hv,ne,rfl⟩ := h
  exact ⟨u,hX hu,v,hY hv,ne,rfl⟩

theorem joins_symm {e : Edge n} {X Y : Set (Fin n)} (h : Joins e X Y) : Joins e Y X := by
  obtain ⟨u,hu,v,hv,ne,rfl⟩ := h
  exact ⟨v,hv,u,hu,ne.symm,Sym2.eq_swap⟩

theorem OLinks.mono {buy : C → Buy n I} {least : I → Edge n} {i : I} {X Y X' Y' : Set (Fin n)}
    (h : OLinks buy least i X Y) (hX : X ⊆ X') (hY : Y ⊆ Y') : OLinks buy least i X' Y' :=
  ⟨joins_mono h.1 hX hY,fun j t e he => joins_mono (h.2 j t e he) hX hY⟩

theorem OLinks.symm {buy : C → Buy n I} {least : I → Edge n} {i : I} {X Y : Set (Fin n)}
    (h : OLinks buy least i X Y) : OLinks buy least i Y X :=
  ⟨joins_symm h.1,fun j t e he => joins_symm (h.2 j t e he)⟩

theorem original_congr {buy : C → Buy n I} {least : I → Edge n} {X Y : Set (Fin n)}
    (h : Original buy least X) (e : X = Y) : Original buy least Y := e ▸ h

/-- The union of original parts connected by joining links is original. -/
theorem original_iUnion {κ : Type} [Fintype κ] {buy : C → Buy n I} {least : I → Edge n}
    (A : κ → Set (Fin n)) (hA : ∀ a, Original buy least (A a)) (E : κ → κ → Prop)
    (hE : ∀ a b, E a b → ∃ i, OLinks buy least i (A a) (A b))
    (a₀ : κ) (conn : ∀ b, Relation.ReflTransGen (fun a b => E a b ∨ E b a) a₀ b) :
    Original buy least (⋃ a, A a) := by
  let good : Finset (Finset κ) :=
    univ.filter fun S => a₀ ∈ S ∧ Original buy least (⋃ a ∈ S, A a)
  have hne : good.Nonempty := by
    refine ⟨{a₀},mem_filter.mpr ⟨mem_univ _,mem_singleton_self _,?_⟩⟩
    exact original_congr (hA a₀) (by ext x; simp)
  obtain ⟨S,hS,hmax⟩ := good.exists_max_image card hne
  obtain ⟨_,h₀,hJ⟩ := mem_filter.mp hS
  have all : ∀ b, b ∈ S := by
    by_contra! hb
    obtain ⟨b,hb⟩ := hb
    have cross : ∀ y, Relation.ReflTransGen (fun a b => E a b ∨ E b a) a₀ y →
        y ∈ S ∨ ∃ x ∈ S, ∃ z, z ∉ S ∧ (E x z ∨ E z x) := by
      intro y p
      induction p with
      | refl => exact .inl h₀
      | @tail u w _ step ih =>
        rcases ih with h|h
        · by_cases hw : w ∈ S
          · exact .inl hw
          · exact .inr ⟨u,h,w,hw,step⟩
        · exact .inr h
    obtain hb'|⟨x,hx,z,hz,hxz⟩ := cross b (conn b)
    · exact hb hb'
    obtain ⟨i,hi⟩ : ∃ i, OLinks buy least i (A x) (A z) := by
      rcases hxz with h|h
      · exact hE x z h
      · obtain ⟨i,hi⟩ := hE z x h
        exact ⟨i,hi.symm⟩
    have link : OLinks buy least i (⋃ a ∈ S, A a) (A z) :=
      hi.mono (fun v hv => Set.mem_iUnion₂.mpr ⟨x,hx,hv⟩) le_rfl
    have merged := Original.merge i hJ (hA z) link.1 link.2
    have mem : insert z S ∈ good := by
      refine mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem h₀,original_congr merged ?_⟩
      ext v
      simp only [Set.mem_union,Set.mem_iUnion,mem_insert,exists_prop]
      constructor
      · rintro (⟨a,ha,hv⟩|hv)
        · exact ⟨a,.inr ha,hv⟩
        · exact ⟨z,.inl rfl,hv⟩
      · rintro ⟨a,rfl|ha,hv⟩
        · exact .inr hv
        · exact .inl ⟨a,ha,hv⟩
    have := hmax _ mem
    rw [card_insert_of_notMem hz] at this
    omega
  refine original_congr hJ ?_
  ext v
  simp only [Set.mem_iUnion,exists_prop]
  constructor
  · rintro ⟨a,_,hv⟩
    exact ⟨a,hv⟩
  · rintro ⟨a,hv⟩
    exact ⟨a,all a,hv⟩

/-- The primary labels of a link of the threshold offer join its two sides. -/
theorem offer_joins {L : Family n} {count : ℕ} (root : Fin n) (heads : Fin count → Heads L)
    (labels : Fin count → Finset (Label n)) (k : Fin count) :
    ∀ j t e, (offer root heads labels).buy j = .primary (k,t) e →
      Joins e ↑((heads k).side false) ↑((heads k).side true) := by
  rintro (p|q) t e h
  · simp only [offer,Sum.elim_inl,Buy.primary.injEq] at h
    obtain ⟨hd,rfl⟩ := h
    obtain ⟨⟨dd,h',t'⟩,hl,hh,ht⟩ := p
    simp only at hd
    subst hd
    have hs : h' ∈ (heads k).side t := (heads k).inside t hh
    have ht' : t' ∈ (heads k).side (!t) := ht
    have ap := (heads k).apart
    cases t
    · refine ⟨h',hs,t',ht',fun e => ?_,rfl⟩
      subst e
      exact disjoint_left.mp ap hs ht'
    · refine ⟨t',ht',h',hs,fun e => ?_,Sym2.eq_swap⟩
      subst e
      exact disjoint_left.mp ap ht' hs
  · simp [offer] at h

end Merge

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}

/-- Every band cell is original for a buy map whose child-tree links and zero-cost links join
their sides with their cheapest and primary labels. -/
theorem original_cell {I C : Type} {buy : C → Buy n I} {least : I → Edge n}
    (Ct : ChildTrees d) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (paid : ∀ (R : d.Region) (e : ↥(Ct.tree R)), ∃ k, OLinks buy least k
      ↑(R.kid (Ct.ends R e).1) ↑(R.kid (Ct.ends R e).2))
    (free : ∀ u v : Fin n, s(u,v) ∈ T → c s(u,v) = 0 → u ≠ v →
      ∃ k, OLinks buy least k {u} {v})
    {i : ℤ} {A : Finset (Fin n)} (ha : d.Cell i A) : Original buy least ↑A := by
  suffices h : ∀ m, ∀ (i : ℤ) (A : Finset (Fin n)), d.Cell i A → A.card = m →
      Original buy least ↑A from h _ i A ha rfl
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
    rw [coe_singleton]
    exact .singleton _
  rcases split_or_zero hT hc ha h1 with ⟨R,hR⟩|hzero
  · -- a region: its children merged along its child tree
    have hkid : ∀ a, R.kid a ⊆ A := fun a => hR ▸ (R.mem_children.mp (R.kid_mem a)).2
    have small : ∀ a, Original buy least ↑(R.kid a) := by
      intro a
      have lt : (R.kid a).card < m := by
        rw [← hm]
        refine card_lt_card ⟨hkid a,fun h => ?_⟩
        have two := R.two_children
        obtain ⟨K',hK',ne⟩ := Finset.exists_mem_ne (by omega : 1 < R.children.card) (R.kid a)
        obtain ⟨w,hw⟩ := (R.mem_children.mp hK').1.nonempty
        have hwA : w ∈ A := hR ▸ (R.mem_children.mp hK').2 hw
        exact disjoint_left.mp (R.children_disjoint (R.kid_mem a) hK' ne.symm) (h hwA) hw
      exact ih _ lt R.level (R.kid a) (R.mem_children.mp (R.kid_mem a)).1 rfl
    have union : (⋃ k : Fin R.children.card, (↑(R.kid k) : Set (Fin n))) = ↑A := by
      ext y
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨k,hy⟩
        exact Finset.mem_coe.mpr (hkid k (Finset.mem_coe.mp hy))
      · intro hy
        have hv' : y ∈ R.P := hR ▸ Finset.mem_coe.mp hy
        rw [← R.child_vertices] at hv'
        obtain ⟨K,hK,hvK⟩ := mem_biUnion.mp hv'
        obtain ⟨k,rfl⟩ := R.kid_onto hK
        exact ⟨k,Finset.mem_coe.mpr hvK⟩
    rw [← union]
    let a₀ : Fin R.children.card := ⟨0,by have := R.two_children; omega⟩
    refine original_iUnion _ small (fun a b => s(a,b) ∈ Ct.tree R) ?_ a₀ ?_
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
  · -- a zero-cost component: its cities merged along its zero-cost Kruskal edges
    have union : (⋃ k : {v // v ∈ A}, ({k.val} : Set (Fin n))) = ↑A := by
      ext y
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨⟨v,hv⟩,hy⟩
        rw [Set.mem_singleton_iff.mp hy]
        exact Finset.mem_coe.mpr hv
      · intro hy
        exact ⟨⟨y,Finset.mem_coe.mp hy⟩,Set.mem_singleton _⟩
    rw [← union]
    refine original_iUnion _ (fun k => .singleton _)
      (fun a b => s(a.val,b.val) ∈ (T ∩ d.F i) ∩ insideEdges A) ?_ ⟨u₀,hu₀⟩ ?_
    · intro a b hab
      have hz := hzero _ hab
      have hT' := (mem_inter.mp (mem_inter.mp hab).1).1
      have hne : a.val ≠ b.val := fun e =>
        (mem_insideEdges.mp (mem_inter.mp hab).2).1 (Sym2.mk_isDiag_iff.mpr e)
      exact free _ _ hT' hz hne
    · intro b
      exact Relation.ReflTransGen.mono (fun p q h => Or.inl h) _ _
        (cell_kruskal_reach hT ha hu₀ b.2)

variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
variable (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The cheapest label of a paid link of the full prescription. -/
theorem full_least_paid (j : Fin (Fintype.card C.Edge)) :
    ((C.fullPrescription T).links L hc hK).least (Fin.castAdd (zeroEdges c T).card j) =
      (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2).least := by
  have h : ∀ j' : Fin C.prescription.count,
      ((C.fullPrescription T).links L hc hK).least (Fin.castAdd (zeroEdges c T).card j') =
        (C.prescription.link j').cheapest := by
    intro j'
    change ((C.fullPrescription T).link (Fin.castAdd (zeroEdges c T).card j')).cheapest = _
    unfold ChildTrees.fullPrescription Prescription.withFree
    dsimp only
    rw [Fin.addCases_left]
  exact h j

/-- The cheapest label of a free link of the full prescription is its edge. -/
theorem full_least_free (k : Fin (zeroEdges c T).card) :
    ((C.fullPrescription T).links L hc hK).least (Fin.natAdd (Fintype.card C.Edge) k) =
      ((zeroEdges c T).equivFin.symm k).val := by
  have h : ∀ k' : Fin (zeroEdges c T).card,
      ((C.fullPrescription T).links L hc hK).least (Fin.natAdd C.prescription.count k') =
        ((zeroEdges c T).equivFin.symm k').val := by
    intro k'
    change ((C.fullPrescription T).link (Fin.natAdd C.prescription.count k')).cheapest = _
    unfold ChildTrees.fullPrescription Prescription.withFree
    dsimp only
    rw [Fin.addCases_right]
    rfl
  exact h k

/-- The original merger tree of the full threshold offer. -/
theorem full_spanning (hT : IsKruskal (-c) T) (root : Fin n) :
    Original (offer root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
      (fullLabels d C (T := T))).buy ((C.fullPrescription T).links L hc hK).least Set.univ := by
  obtain ⟨i,hi⟩ := cell_univ (d := d) hn
  have h := original_cell (buy := (offer root (fullHeads d hn (keep := keep) (htop := htop)
    (hsingle := hsingle) C hT) (fullLabels d C (T := T))).buy)
    (least := ((C.fullPrescription T).links L hc hK).least) C hT hc ?paid ?free hi
  · rwa [coe_univ] at h
  case paid =>
    intro R e
    refine ⟨Fin.castAdd _ (Fintype.equivFin C.Edge ⟨R,e⟩),?_,?_⟩
    · have hl := full_least_paid (T := T) C L hc hK (Fintype.equivFin C.Edge ⟨R,e⟩)
      rw [Equiv.symm_apply_apply] at hl
      change Joins (((C.fullPrescription T).links L hc hK).least
        (Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,e⟩))) _ _
      rw [hl]
      obtain ⟨⟨p,q⟩,hp,hq,he⟩ := least_ends d (C.adj R e)
      refine ⟨p,hp,q,hq,fun h => ?_,he⟩
      subst h
      exact disjoint_left.mp (C.adj R e).sep hp hq
    · intro j t e' he'
      have h := offer_joins root _ _ _ j t e' he'
      have eq : fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT
          (Fin.castAdd _ (Fintype.equivFin C.Edge ⟨R,e⟩)) = paidHeads d hn (C.adj R e) := by
        unfold fullHeads
        rw [Fin.addCases_left,Equiv.symm_apply_apply]
      rw [eq,(paidHeads_spec d hn (C.adj R e)).1,(paidHeads_spec d hn (C.adj R e)).2] at h
      exact h
  case free =>
    intro u v hm hz huv
    have mem : s(u,v) ∈ zeroEdges c T := mem_filter.mpr ⟨hm,hz⟩
    set k := (zeroEdges c T).equivFin ⟨s(u,v),mem⟩
    have hk : ((zeroEdges c T).equivFin.symm k).val = s(u,v) := by simp [k]
    refine ⟨Fin.natAdd _ k,?_,?_⟩
    · have hl := full_least_free (T := T) C L hc hK k
      rw [hk] at hl
      change Joins (((C.fullPrescription T).links L hc hK).least
        (Fin.natAdd (Fintype.card C.Edge) k)) _ _
      rw [hl]
      exact ⟨u,rfl,v,rfl,huv,rfl⟩
    · intro j t e' he'
      have h := offer_joins root _ _ _ j t e' he'
      have eq : fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT
          (Fin.natAdd _ k) = freeHeads d hn hT k := by
        unfold fullHeads
        rw [Fin.addCases_right]
      rw [eq,(freeHeads_spec d hn hT k).1,(freeHeads_spec d hn hT k).2,coe_singleton,
        coe_singleton] at h
      have out : s(((zeroEdges c T).equivFin.symm k).val.out.1,
          ((zeroEdges c T).equivFin.symm k).val.out.2) = s(u,v) := by
        rw [← hk]
        exact Quot.out_eq _
      rcases Sym2.eq_iff.mp out with ⟨e1,e2⟩|⟨e1,e2⟩
      · rw [e1,e2] at h
        exact h
      · rw [e1,e2] at h
        exact joins_symm h

/-- Every column of the full threshold offer is `Good` for the cheapest labels of the common
links. -/
theorem full_good (hT : IsKruskal (-c) T) (root : Fin n) :
    ∀ j, ((offer root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
      (fullLabels d C (T := T))).buy j).Good c ((C.fullPrescription T).links L hc hK).least := by
  refine offer_good root _ _ c _ ?_ ?_
  · intro i
    induction i using Fin.addCases with
    | left j =>
      unfold fullLabels
      rw [Fin.addCases_left]
      intro e he
      exact (mem_filter.mp (off_label (Adjacency.sep _) he)).2
    | right k =>
      unfold fullLabels
      rw [Fin.addCases_right]
      intro e he
      rw [mem_singleton.mp he]
      exact hT.1.1 _ (mem_filter.mp ((zeroEdges c T).equivFin.symm k).2).1
  · intro i
    induction i using Fin.addCases with
    | left j =>
      unfold fullLabels
      rw [Fin.addCases_left]
      intro e he
      have hl := full_least_paid (T := T) C L hc hK j
      have h := (Adjacency.cheapest _).2 e he
      rw [← hl] at h
      exact h
    | right k =>
      unfold fullLabels
      rw [Fin.addCases_right]
      intro e he
      obtain rfl := mem_singleton.mp he
      exact (congrArg c (full_least_free (T := T) C L hc hK k)).le

section Flows
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix Twins Cover.CycleTree

variable (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)

/-- The valid tests at each node of the full threshold diagram. -/
def fullTests (p : (Ret d hn keep htop hsingle).Node) :
    Finset (Test ((Ret d hn keep htop hsingle).Child p)) :=
  univ.filter fun X => X.Valid ((fullDiagram hn C hn2 hT hc root (keep := keep) (htop := htop)
    (hsingle := hsingle)).adj p)

theorem full_all : ∀ p X, X ∈ fullTests hn C hc hn2 hT root (keep := keep) (htop := htop)
    (hsingle := hsingle) p ↔ X.Valid ((fullDiagram hn C hn2 hT hc root (keep := keep)
      (htop := htop) (hsingle := hsingle)).adj p) := by
  intro p X
  simp [fullTests]

/-- `Diagram.OnFlows` for the full threshold diagram on the common links of the full
prescription: every structural hypothesis of `OnFlows.of_prices` is proved, leaving the pool,
the signed input, the unit prices and the scalar inequality. -/
theorem fullFlows {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (pool : PrimaryFlow (offer root (fullHeads d hn (keep := keep) (htop := htop)
      (hsingle := hsingle) C hT) (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s)
    (est : (fullDiagram hn C hn2 hT hc root (keep := keep) (htop := htop)
      (hsingle := hsingle)).ProjAt c)
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (price : ∀ l, 0 < pool.weight l →
      costs (offer root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
        (fullLabels d C (T := T))) c (pool.column l) ≤
      unit ((fullDiagram hn C hn2 hT hc root (keep := keep) (htop := htop)
        (hsingle := hsingle)).tail l.1))
    (wall : (Ret d hn keep htop hsingle).Node × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (supply : ∀ r : Rows (fullTests hn C hc hn2 hT root (keep := keep) (htop := htop)
        (hsingle := hsingle)), r.snd.val.wallSize = 1 →
      2 + Retention.eta z < cutSum (splitPoint x root)
        (outer (Ret d hn keep htop hsingle).cells r \ inner (Ret d hn keep htop hsingle).cells r) →
      costs (offer root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
        (fullLabels d C (T := T))) c
        (pool.least (fullDiagram hn C hn2 hT hc root (keep := keep) (htop := htop)
          (hsingle := hsingle)) (full_all hn C hc hn2 hT root) r) ≤
      wall (r.fst,outer (Ret d hn keep htop hsingle).cells r \
        inner (Ret d hn keep htop hsingle).cells r))
    (final : (Column.J:ℝ)*pool.loss ((C.fullPrescription T).links L hc hK).ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails (fullDiagram hn C hn2 hT hc root (keep := keep)
        (htop := htop) (hsingle := hsingle)), unit U * PrimaryFlow.Program.volumeCap x root z U) +
      (∑ k ∈ allWallKeys (Ret d hn keep htop hsingle).cells (fullTests hn C hc hn2 hT root
        (keep := keep) (htop := htop) (hsingle := hsingle)),
        wall k * PrimaryFlow.Program.volumeCap x root z k.2) ≤
      (Column.J:ℝ)*tab.value z) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z :=
  OnFlows.of_prices hz (fullDiagram hn C hn2 hT hc root (keep := keep) (htop := htop)
      (hsingle := hsingle))
    (fullDiagram_admissible hn C hn2 hT hc root) (fullDiagram_nested hn C hn2 hT hc root)
    (C.full_count hn hc hT) (full_all hn C hc hn2 hT root) (full_good hn C L hc hK hT root)
    (C.full_off L hc hT hK) (full_spanning hn C L hc hK hT root) pool est
    (fullDiagram_virtual hn C hn2 hT hc root) unit unn price wall wnn supply final

end Flows

end Reservations.Laminar
