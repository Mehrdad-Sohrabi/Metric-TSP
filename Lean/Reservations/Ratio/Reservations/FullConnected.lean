import Reservations.FullDiagram

/-!
# The virtual edges connect the children of every node

Fix a node `p` of the retained family. For a band cell `K` inside `p`, the
children of `p` that meet `K` are connected by the virtual edges at `p`.
By strong induction on `K`, as in `joined_cell`: a zero-cost component is
crossed by free links between single cities, and a region by its child-tree
links. A link whose two sides lie in one child of `p` needs no virtual
edge; otherwise its owner is `p` and its two heads are adjacent at `p`.
Taking `K = p` (all cities form a band cell) gives `Diagram.connected` for
the threshold diagram on the full prescription.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : ℕ}

theorem virtualAdj_symm {L : Family n} {count : ℕ} {heads : Fin count → Heads L} {p : L.Node}
    {a b : L.Child p} (h : virtualAdj heads p a b) : virtualAdj heads p b a := by
  obtain ⟨i,ho,bb,h1,h2⟩ := h
  exact ⟨i,ho,!bb,h2,by rw [Bool.not_not]; exact h1⟩

/-- Groups of related points, linked along a connected relation, are all related. -/
theorem groups_related {X κ : Type} (Rel : X → X → Prop) (rsymm : ∀ x y, Rel x y → Rel y x)
    (rtrans : ∀ x y z, Rel x y → Rel y z → Rel x z) (M : κ → Set X)
    (hM : ∀ a, ∀ x ∈ M a, ∀ y ∈ M a, Rel x y) (E : κ → κ → Prop)
    (hE : ∀ a b, E a b → ∃ x ∈ M a, ∃ y ∈ M b, Rel x y) (a₀ : κ) {x₀ : X} (h₀ : x₀ ∈ M a₀)
    (conn : ∀ a, Relation.ReflTransGen (fun a b => E a b ∨ E b a) a₀ a) :
    ∀ a b, ∀ x ∈ M a, ∀ y ∈ M b, Rel x y := by
  have reach : ∀ a, ∀ y ∈ M a, Rel x₀ y := by
    intro a
    induction conn a with
    | refl => exact fun y hy => hM a₀ x₀ h₀ y hy
    | @tail u w _ step ih =>
      intro z hz
      rcases step with h|h
      · obtain ⟨x',hx',y,hy,r⟩ := hE u w h
        exact rtrans _ _ _ (ih x' hx') (rtrans _ _ _ r (hM w y hy z hz))
      · obtain ⟨y,hy,x',hx',r⟩ := hE w u h
        exact rtrans _ _ _ (ih x' hx') (rtrans _ _ _ (rsymm _ _ r) (hM w y hy z hz))
  intro a b x hx y hy
  exact rtrans _ _ _ (rsymm _ _ (reach a x hx)) (reach b y hy)

variable {c x : Vec n} {d : Bands c x}

/-- All cities form a band cell. -/
theorem cell_univ (hn : 0 < n) : ∃ i, d.Cell i univ := by
  obtain ⟨M,hM⟩ : ∃ M : ℝ, ∀ e : Sym2 (Fin n), c e < M :=
    ⟨(∑ e : Sym2 (Fin n), |c e|) + 1,fun e => by
      have := single_le_sum (f := fun e => |c e|) (fun e _ => abs_nonneg (c e)) (mem_univ e)
      linarith [le_abs_self (c e)]⟩
  have hu : 0 < d.u := zero_lt_one.trans d.hu.1
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (M / d.u) (by norm_num : (1:ℝ) < 1.07248769684326)
  refine ⟨k,?_⟩
  have hs : M < d.s k := by
    unfold Bands.s
    rw [zpow_natCast]
    rwa [div_lt_iff₀ hu] at hk
  obtain ⟨v,_⟩ : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  refine ⟨(edgeGraph (d.F k)).connectedComponentMk v,?_⟩
  ext w
  simp only [mem_univ,true_iff]
  refine mem_compVerts.mpr (SimpleGraph.ConnectedComponent.sound ?_)
  by_cases e : w = v
  · rw [e]
  · refine (SimpleGraph.Adj.reachable (edgeGraph_adj.mpr ⟨?_,e⟩))
    have hE : s(w,v) ∈ edgeFinset n := mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp e⟩
    exact mem_filter.mpr ⟨hE,(hM _).trans hs⟩

variable {T : Finset (Label n)}

/-- A band cell with at least two cities is the upper cell of a region, or all Kruskal edges
inside it cost zero. -/
theorem split_or_zero (hT : IsKruskal (-c) T) (hc : IsMetric c) {i : ℤ} {K : Finset (Fin n)}
    (hK : d.Cell i K) (h2 : ¬ K.card ≤ 1) :
    (∃ R : d.Region, R.P = K) ∨ ∀ e ∈ (T ∩ d.F i) ∩ insideEdges K, c e = 0 := by
  set S := (T ∩ d.F i) ∩ insideEdges K with hS
  have hcard : S.card + 1 = K.card := hK.tree_card hT
  have hSne : S.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨e₀,he₀,hmax⟩ := S.exists_max_image c hSne
  obtain ⟨heT,heF⟩ := mem_inter.mp (mem_inter.mp he₀).1
  have heIn := (mem_inter.mp he₀).2
  rcases (hc.nonneg e₀).lt_or_eq with hpos|hzero
  · left
    obtain ⟨lo,hi⟩ := d.index_spec e₀ hpos
    set j := d.index e₀
    induction e₀ using Sym2.ind with
    | _ u₁ v₁ =>
    have hu₁ := (mem_insideEdges.mp heIn).2 u₁ (Sym2.mem_mk_left u₁ v₁)
    have hv₁ := (mem_insideEdges.mp heIn).2 v₁ (Sym2.mem_mk_right u₁ v₁)
    have hji : j < i := by
      by_contra! h
      have := d.monotone h
      linarith [(mem_filter.mp heF).2]
    let Cu := (edgeGraph (d.F (j+1))).connectedComponentMk u₁
    have hP : d.Cell (j+1) (compVerts Cu) := ⟨Cu,rfl⟩
    have hPA : compVerts Cu = K := by
      apply Subset.antisymm
      · exact hP.mono hK (by omega) (mem_compVerts.mpr rfl) hu₁
      · intro w hw
        have p := cell_kruskal_reach hT hK hu₁ hw
        have reach : (edgeGraph (d.F (j+1))).Reachable u₁ w := by
          suffices ∀ y : {v // v ∈ K}, Relation.ReflTransGen
              (fun a b : {v // v ∈ K} => s(a.val,b.val) ∈ S) ⟨u₁,hu₁⟩ y →
              (edgeGraph (d.F (j+1))).Reachable u₁ y.val from this _ p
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
    let Cl := (edgeGraph (d.F j)).connectedComponentMk u₁
    have hU : d.Cell j (compVerts Cl) := ⟨Cl,rfl⟩
    have hUA : compVerts Cl ⊂ K := by
      refine ⟨hU.mono hK hji.le (mem_compVerts.mpr rfl) hu₁,fun h => ?_⟩
      have hv := h hv₁
      exact mst_separates hT heT lo (hU.reach (mem_compVerts.mpr rfl) hv)
    exact ⟨⟨j,K,hP,⟨_,hU,hUA⟩⟩,rfl⟩
  · right
    intro e he
    exact le_antisymm ((hmax e he).trans hzero.symm.le) (hc.nonneg e)

variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}

/-- A city of a node with another city lies in a child of the node. -/
theorem child_at (p : (Ret d hn keep htop hsingle).Node) {v w : Fin n} (hv : v ∈ p.val)
    (hw : w ∈ p.val) (ne : v ≠ w) :
    ∃ dd : (Ret d hn keep htop hsingle).Child p, v ∈ dd.val.val := by
  have hs : p.val ≠ {v} := fun h => ne (by rw [h] at hw; exact (mem_singleton.mp hw).symm)
  obtain ⟨e,he,hve⟩ := (Ret d hn keep htop hsingle).point_child hv hs
  exact ⟨⟨e,he⟩,hve⟩

theorem child_eq {p : (Ret d hn keep htop hsingle).Node}
    {d₁ d₂ : (Ret d hn keep htop hsingle).Child p} {v : Fin n}
    (h1 : v ∈ d₁.val.val) (h2 : v ∈ d₂.val.val) : d₁ = d₂ := by
  by_contra ne
  have dis := (Ret d hn keep htop hsingle).children_disjoint d₁.2 d₂.2
    (fun e => ne (Subtype.ext e))
  exact disjoint_left.mp dis h1 h2

/-- The owner of a set inside a node is the node, or the set lies in one child. -/
theorem owner_or_child (p : (Ret d hn keep htop hsingle).Node) {S : Finset (Fin n)}
    (hS : S.Nonempty) (hSp : S ⊆ p.val) :
    (Ret d hn keep htop hsingle).least S hS = p ∨
      ∃ dd : (Ret d hn keep htop hsingle).Child p, S ⊆ dd.val.val := by
  have le := ((Ret d hn keep htop hsingle).least_spec S hS).2 p hSp
  rcases le.eq_or_lt with e|lt
  · exact .inl e
  · obtain ⟨dd,hdd,hle⟩ := (Ret d hn keep htop hsingle).below_child lt
    exact .inr ⟨⟨dd,hdd⟩,(((Ret d hn keep htop hsingle).least_spec S hS).1).trans hle⟩

/-- A head of a link owned by `p`, as a child of `p`. -/
def headChild {count : ℕ} (heads : Fin count → Heads (Ret d hn keep htop hsingle))
    {p : (Ret d hn keep htop hsingle).Node} (k : Fin count) (ho : (heads k).owner = p)
    (b : Bool) : (Ret d hn keep htop hsingle).Child p :=
  ⟨(heads k).head b,ho ▸ (heads k).isChild b⟩

theorem headChild_adj {count : ℕ} (heads : Fin count → Heads (Ret d hn keep htop hsingle))
    {p : (Ret d hn keep htop hsingle).Node} (k : Fin count) (ho : (heads k).owner = p) :
    virtualAdj heads p (headChild hn heads k ho false) (headChild hn heads k ho true) :=
  ⟨k,ho,false,rfl,rfl⟩

theorem headChild_inside {count : ℕ} (heads : Fin count → Heads (Ret d hn keep htop hsingle))
    {p : (Ret d hn keep htop hsingle).Node} (k : Fin count) (ho : (heads k).owner = p)
    (b : Bool) : (headChild hn heads k ho b).val.val ⊆ (heads k).side b :=
  (heads k).inside b

variable (C : ChildTrees d)

/-- The children of a node meeting a band cell inside it are connected by virtual edges. -/
theorem conn_cell (hT : IsKruskal (-c) T) (hc : IsMetric c) (p : (Ret d hn keep htop hsingle).Node) :
    ∀ (i : ℤ) (K : Finset (Fin n)), d.Cell i K → K ⊆ p.val →
      ∀ d₁ d₂ : (Ret d hn keep htop hsingle).Child p, (d₁.val.val ∩ K).Nonempty →
        (d₂.val.val ∩ K).Nonempty →
        Relation.ReflTransGen (virtualAdj (fullHeads d hn (keep := keep) (htop := htop)
          (hsingle := hsingle) C hT) p) d₁ d₂ := by
  set heads := fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT with hheads
  set Rel := Relation.ReflTransGen (virtualAdj heads p) with hRel
  have rsymm : ∀ a b, Rel a b → Rel b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact .head (virtualAdj_symm hbc) ih
  have rtrans : ∀ a b c, Rel a b → Rel b c → Rel a c := fun a b c h h' => h.trans h'
  suffices key : ∀ m, ∀ (i : ℤ) (K : Finset (Fin n)), d.Cell i K → K ⊆ p.val → K.card = m →
      ∀ d₁ d₂ : (Ret d hn keep htop hsingle).Child p, (d₁.val.val ∩ K).Nonempty →
        (d₂.val.val ∩ K).Nonempty → Rel d₁ d₂ by
    intro i K hK hKp d₁ d₂ h₁ h₂
    exact key _ i K hK hKp rfl d₁ d₂ h₁ h₂
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i K hK hKp hm d₁ d₂ h₁ h₂
  obtain ⟨v₁,hv₁⟩ := h₁
  obtain ⟨v₂,hv₂⟩ := h₂
  obtain ⟨hv₁d,hv₁K⟩ := mem_inter.mp hv₁
  obtain ⟨hv₂d,hv₂K⟩ := mem_inter.mp hv₂
  by_cases h1 : K.card ≤ 1
  · have e : v₁ = v₂ := card_le_one.mp h1 v₁ hv₁K v₂ hv₂K
    subst e
    have : d₁ = d₂ := child_eq hn hv₁d hv₂d
    subst this
    exact .refl
  obtain ⟨w₀,hw₀,hne0⟩ : ∃ w ∈ K, w ≠ v₁ := by
    by_contra! h
    exact h1 (card_le_one.mpr fun a ha b hb => (h a ha).trans (h b hb).symm)
  have other : ∀ v ∈ K, ∃ w ∈ K, w ≠ v := by
    intro v hv
    by_cases e : v = v₁
    · exact ⟨w₀,hw₀,e ▸ hne0⟩
    · exact ⟨v₁,hv₁K,fun h => e h.symm⟩
  have childOf : ∀ v ∈ K, ∃ dd : (Ret d hn keep htop hsingle).Child p, v ∈ dd.val.val := by
    intro v hv
    obtain ⟨w,hw,ne⟩ := other v hv
    exact child_at hn p (hKp hv) (hKp hw) (Ne.symm ne)
  rcases split_or_zero hT hc hK h1 with ⟨R,hR⟩|hzero
  · -- a region: its children along its child tree
    have hkid : ∀ a, R.kid a ⊆ K := fun a => hR ▸ (R.mem_children.mp (R.kid_mem a)).2
    have hkidc : ∀ a, d.Cell R.level (R.kid a) := fun a => (R.mem_children.mp (R.kid_mem a)).1
    have small : ∀ a, (R.kid a).card < m := by
      intro a
      rw [← hm]
      refine card_lt_card ⟨hkid a,fun h => ?_⟩
      have two := R.two_children
      obtain ⟨K',hK',ne⟩ := Finset.exists_mem_ne (by omega : 1 < R.children.card) (R.kid a)
      obtain ⟨w,hw⟩ := (R.mem_children.mp hK').1.nonempty
      have hwK : w ∈ K := hR ▸ (R.mem_children.mp hK').2 hw
      exact disjoint_left.mp (R.children_disjoint (R.kid_mem a) hK' ne.symm) (h hwK) hw
    let M : Fin R.children.card → Set ((Ret d hn keep htop hsingle).Child p) :=
      fun a => {dd | (dd.val.val ∩ R.kid a).Nonempty}
    have hM : ∀ a, ∀ x ∈ M a, ∀ y ∈ M a, Rel x y := fun a x hx y hy =>
      ih _ (small a) R.level (R.kid a) (hkidc a) ((hkid a).trans hKp) rfl x y hx hy
    have hE : ∀ a b, s(a,b) ∈ C.tree R → ∃ x ∈ M a, ∃ y ∈ M b, Rel x y := by
      intro a b hab
      let e : ↥(C.tree R) := ⟨s(a,b),hab⟩
      let k := Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,e⟩)
      have hk : heads k = paidHeads d hn (C.adj R e) := by
        rw [hheads]
        unfold fullHeads
        rw [Fin.addCases_left,Equiv.symm_apply_apply]
      obtain ⟨s0,s1⟩ := paidHeads_spec d hn (keep := keep) (htop := htop) (hsingle := hsingle)
        (C.adj R e)
      have ho := paidHeads_owner d hn (keep := keep) (htop := htop) (hsingle := hsingle)
        (C.adj R e)
      have ends := C.ends_mk R e
      have hU : (C.adj R e).U ⊆ p.val := (hkid _).trans hKp
      have hV : (C.adj R e).V ⊆ p.val := (hkid _).trans hKp
      have hne : ((C.adj R e).U ∪ (C.adj R e).V).Nonempty :=
        ((hkidc (C.ends R e).1).nonempty).mono subset_union_left
      rcases owner_or_child hn p hne (union_subset hU hV) with hop|⟨dd,hdd⟩
      · have ho' : (heads k).owner = p := by
          rw [hk,ho]
          exact hop
        have hf := headChild_inside hn heads k ho' false
        have ht := headChild_inside hn heads k ho' true
        rw [hk,s0] at hf
        rw [hk,s1] at ht
        have nf : ((headChild hn heads k ho' false).val.val ∩ (C.adj R e).U).Nonempty := by
          obtain ⟨w,hw⟩ := (Ret d hn keep htop hsingle).ne _ (headChild hn heads k ho' false).val.2
          exact ⟨w,mem_inter.mpr ⟨hw,hf hw⟩⟩
        have nt : ((headChild hn heads k ho' true).val.val ∩ (C.adj R e).V).Nonempty := by
          obtain ⟨w,hw⟩ := (Ret d hn keep htop hsingle).ne _ (headChild hn heads k ho' true).val.2
          exact ⟨w,mem_inter.mpr ⟨hw,ht hw⟩⟩
        have adj := Relation.ReflTransGen.single (headChild_adj hn heads k ho')
        change s((C.ends R e).1,(C.ends R e).2) = s(a,b) at ends
        rcases Sym2.eq_iff.mp ends with ⟨e1,e2⟩|⟨e1,e2⟩
        · refine ⟨_,?_,_,?_,adj⟩
          · change ((headChild hn heads k ho' false).val.val ∩ R.kid a).Nonempty
            rw [← e1]; exact nf
          · change ((headChild hn heads k ho' true).val.val ∩ R.kid b).Nonempty
            rw [← e2]; exact nt
        · refine ⟨_,?_,_,?_,rsymm _ _ adj⟩
          · change ((headChild hn heads k ho' true).val.val ∩ R.kid a).Nonempty
            rw [← e2]; exact nt
          · change ((headChild hn heads k ho' false).val.val ∩ R.kid b).Nonempty
            rw [← e1]; exact nf
      · have nU : (dd.val.val ∩ (C.adj R e).U).Nonempty := by
          obtain ⟨w,hw⟩ := (hkidc (C.ends R e).1).nonempty
          exact ⟨w,mem_inter.mpr ⟨hdd (mem_union_left _ hw),hw⟩⟩
        have nV : (dd.val.val ∩ (C.adj R e).V).Nonempty := by
          obtain ⟨w,hw⟩ := (hkidc (C.ends R e).2).nonempty
          exact ⟨w,mem_inter.mpr ⟨hdd (mem_union_right _ hw),hw⟩⟩
        change s((C.ends R e).1,(C.ends R e).2) = s(a,b) at ends
        refine ⟨dd,?_,dd,?_,.refl⟩
        · rcases Sym2.eq_iff.mp ends with ⟨e1,_⟩|⟨_,e2⟩
          · change (dd.val.val ∩ R.kid a).Nonempty
            rw [← e1]; exact nU
          · change (dd.val.val ∩ R.kid a).Nonempty
            rw [← e2]; exact nV
        · rcases Sym2.eq_iff.mp ends with ⟨_,e2⟩|⟨e1,_⟩
          · change (dd.val.val ∩ R.kid b).Nonempty
            rw [← e2]; exact nV
          · change (dd.val.val ∩ R.kid b).Nonempty
            rw [← e1]; exact nU
    have inKid : ∀ v ∈ K, ∃ a, v ∈ R.kid a := by
      intro v hv
      have hv' : v ∈ R.P := hR ▸ hv
      rw [← R.child_vertices] at hv'
      obtain ⟨K',hK',hvK⟩ := mem_biUnion.mp hv'
      obtain ⟨a,rfl⟩ := R.kid_onto hK'
      exact ⟨a,hvK⟩
    obtain ⟨a₁,ha₁⟩ := inKid v₁ hv₁K
    obtain ⟨a₂,ha₂⟩ := inKid v₂ hv₂K
    have conn : ∀ b, Relation.ReflTransGen (fun a b => s(a,b) ∈ C.tree R ∨ s(b,a) ∈ C.tree R)
        a₁ b := by
      intro b
      have r : (edgeGraph (C.tree R)).Reachable a₁ b := by
        rw [(C.forest R).reach]
        exact R.full_reach a₁ b
      refine Relation.ReflTransGen.mono ?_ _ _ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp r)
      intro p q h
      exact Or.inl (edgeGraph_adj.mp h).1
    exact groups_related Rel rsymm rtrans M hM (fun a b => s(a,b) ∈ C.tree R) hE a₁
      (show d₁ ∈ M a₁ from ⟨v₁,mem_inter.mpr ⟨hv₁d,ha₁⟩⟩) conn a₁ a₂ d₁
      ⟨v₁,mem_inter.mpr ⟨hv₁d,ha₁⟩⟩ d₂ ⟨v₂,mem_inter.mpr ⟨hv₂d,ha₂⟩⟩
  · -- a zero-cost component: its cities along its zero-cost Kruskal edges
    let M : {v // v ∈ K} → Set ((Ret d hn keep htop hsingle).Child p) :=
      fun v => {dd | v.val ∈ dd.val.val}
    have hM : ∀ a, ∀ x ∈ M a, ∀ y ∈ M a, Rel x y := by
      intro a x hx y hy
      have : x = y := child_eq hn hx hy
      subst this
      exact .refl
    have hE : ∀ a b : {v // v ∈ K}, s(a.val,b.val) ∈ (T ∩ d.F i) ∩ insideEdges K →
        ∃ x ∈ M a, ∃ y ∈ M b, Rel x y := by
      intro a b hab
      obtain ⟨x,hx⟩ := childOf a.val a.2
      obtain ⟨y,hy⟩ := childOf b.val b.2
      by_cases hxy : x = y
      · subst hxy
        exact ⟨x,hx,x,hy,.refl⟩
      have hz := hzero _ hab
      have hTm := (mem_inter.mp (mem_inter.mp hab).1).1
      have mem : s(a.val,b.val) ∈ zeroEdges c T := mem_filter.mpr ⟨hTm,hz⟩
      let k := Fin.natAdd (Fintype.card C.Edge) ((zeroEdges c T).equivFin ⟨s(a.val,b.val),mem⟩)
      have hk : heads k = freeHeads d hn hT ((zeroEdges c T).equivFin ⟨s(a.val,b.val),mem⟩) := by
        rw [hheads]
        unfold fullHeads
        rw [Fin.addCases_right]
      set k' := (zeroEdges c T).equivFin ⟨s(a.val,b.val),mem⟩
      obtain ⟨s0,s1⟩ := freeHeads_spec d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k'
      have ho := freeHeads_owner d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k'
      have hk' : ((zeroEdges c T).equivFin.symm k').val = s(a.val,b.val) := by simp [k']
      have out : s(((zeroEdges c T).equivFin.symm k').val.out.1,
          ((zeroEdges c T).equivFin.symm k').val.out.2) = s(a.val,b.val) := by
        rw [← hk']
        exact Quot.out_eq _
      set a' := ((zeroEdges c T).equivFin.symm k').val.out.1
      set b' := ((zeroEdges c T).equivFin.symm k').val.out.2
      have ha' : a' ∈ K ∧ b' ∈ K := by
        rcases Sym2.eq_iff.mp out with ⟨e1,e2⟩|⟨e1,e2⟩
        · exact ⟨e1 ▸ a.2,e2 ▸ b.2⟩
        · exact ⟨e1 ▸ b.2,e2 ▸ a.2⟩
      have hsub : ({a'} ∪ {b'} : Finset (Fin n)) ⊆ p.val := by
        intro w hw
        rcases mem_union.mp hw with h|h
        · rw [mem_singleton.mp h]; exact hKp ha'.1
        · rw [mem_singleton.mp h]; exact hKp ha'.2
      rcases owner_or_child hn p ((singleton_nonempty a').mono subset_union_left) hsub with
        hop|⟨dd,hdd⟩
      · have ho' : (heads k).owner = p := by
          rw [hk,ho]
          exact hop
        have hf := headChild_inside hn heads k ho' false
        have ht := headChild_inside hn heads k ho' true
        rw [hk,s0] at hf
        rw [hk,s1] at ht
        have af : a' ∈ (headChild hn heads k ho' false).val.val := by
          obtain ⟨w,hw⟩ := (Ret d hn keep htop hsingle).ne _ (headChild hn heads k ho' false).val.2
          have := mem_singleton.mp (hf hw)
          rw [this] at hw
          exact hw
        have bt : b' ∈ (headChild hn heads k ho' true).val.val := by
          obtain ⟨w,hw⟩ := (Ret d hn keep htop hsingle).ne _ (headChild hn heads k ho' true).val.2
          have := mem_singleton.mp (ht hw)
          rw [this] at hw
          exact hw
        have adj := Relation.ReflTransGen.single (headChild_adj hn heads k ho')
        rcases Sym2.eq_iff.mp out with ⟨e1,e2⟩|⟨e1,e2⟩
        · rw [e1] at af
          rw [e2] at bt
          have hxf : x = headChild hn heads k ho' false := child_eq hn hx af
          have hyt : y = headChild hn heads k ho' true := child_eq hn hy bt
          exact ⟨x,hx,y,hy,hxf ▸ hyt ▸ adj⟩
        · rw [e1] at af
          rw [e2] at bt
          have hxt : x = headChild hn heads k ho' true := child_eq hn hx bt
          have hyf : y = headChild hn heads k ho' false := child_eq hn hy af
          exact ⟨x,hx,y,hy,hxt ▸ hyf ▸ rsymm _ _ adj⟩
      · exfalso
        apply hxy
        have hab' : a.val ∈ dd.val.val ∧ b.val ∈ dd.val.val := by
          rcases Sym2.eq_iff.mp out with ⟨e1,e2⟩|⟨e1,e2⟩
          · exact ⟨e1 ▸ hdd (mem_union_left _ (mem_singleton_self _)),
              e2 ▸ hdd (mem_union_right _ (mem_singleton_self _))⟩
          · exact ⟨e2 ▸ hdd (mem_union_right _ (mem_singleton_self _)),
              e1 ▸ hdd (mem_union_left _ (mem_singleton_self _))⟩
        exact (child_eq hn hx hab'.1).trans (child_eq hn hy hab'.2).symm
    have conn : ∀ b : {v // v ∈ K}, Relation.ReflTransGen
        (fun a b : {v // v ∈ K} => s(a.val,b.val) ∈ (T ∩ d.F i) ∩ insideEdges K ∨
          s(b.val,a.val) ∈ (T ∩ d.F i) ∩ insideEdges K) ⟨v₁,hv₁K⟩ b := fun b =>
      Relation.ReflTransGen.mono (fun p q h => Or.inl h) _ _ (cell_kruskal_reach hT hK hv₁K b.2)
    exact groups_related Rel rsymm rtrans M hM _ hE ⟨v₁,hv₁K⟩
      (show d₁ ∈ M ⟨v₁,hv₁K⟩ from hv₁d) conn ⟨v₁,hv₁K⟩ ⟨v₂,hv₂K⟩ d₁ hv₁d d₂ hv₂d

/-- The virtual edges connect the children of every node of the retained family. -/
theorem full_connected (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (p : (Ret d hn keep htop hsingle).Node) (d₁ d₂ : (Ret d hn keep htop hsingle).Child p) :
    Relation.ReflTransGen (virtualAdj (fullHeads d hn (keep := keep) (htop := htop)
      (hsingle := hsingle) C hT) p) d₁ d₂ := by
  have sub : ∀ dd : (Ret d hn keep htop hsingle).Child p, dd.val.val ⊆ p.val := fun dd =>
    (Finset.ssubset_iff_subset_ne.mp ((Ret d hn keep htop hsingle).lt_iff.mp
      ((Ret d hn keep htop hsingle).mem_children.mp dd.2).1)).1
  have meets : ∀ (K : Finset (Fin n)), p.val ⊆ K →
      ∀ dd : (Ret d hn keep htop hsingle).Child p, (dd.val.val ∩ K).Nonempty := by
    intro K hK dd
    obtain ⟨w,hw⟩ := (Ret d hn keep htop hsingle).ne _ dd.val.2
    exact ⟨w,mem_inter.mpr ⟨hw,hK (sub dd hw)⟩⟩
  have hp := ((Family.mem_restrict (ofBands d hn)).mp p.2).1
  rcases (mem_ofBands d hn).mp hp with ⟨i,hi⟩|hu|⟨v,hv⟩
  · exact conn_cell hn C hT hc p i p.val hi subset_rfl d₁ d₂ (meets _ subset_rfl d₁)
      (meets _ subset_rfl d₂)
  · obtain ⟨i,hi⟩ := cell_univ (d := d) hn
    exact conn_cell hn C hT hc p i univ hi (by rw [hu]) d₁ d₂ (meets _ (subset_univ _) d₁)
      (meets _ (subset_univ _) d₂)
  · exfalso
    have lt := (Ret d hn keep htop hsingle).lt_iff.mp
      ((Ret d hn keep htop hsingle).mem_children.mp d₁.2).1
    rw [hv] at lt
    obtain ⟨w,hw⟩ := (Ret d hn keep htop hsingle).ne _ d₁.val.2
    obtain ⟨hs,hne⟩ := Finset.ssubset_iff_subset_ne.mp lt
    rcases Finset.subset_singleton_iff.mp hs with h|h
    · rw [h] at hw
      exact absurd hw (Finset.notMem_empty w)
    · exact hne h

/-- The threshold diagram on the full prescription, with every field proved. -/
def fullDiagram (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (hc : IsMetric c) (root : Fin n) :
    Diagram (offer root (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT)
      (fullLabels d C (T := T))) (Ret d hn keep htop hsingle).cells :=
  diagram root _ _ hn2 (fun p d₁ d₂ => full_connected hn C hT hc p d₁ d₂)
    (full_internal hT hc root) (full_original hT hc root)

theorem fullDiagram_admissible (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (root : Fin n) : (fullDiagram hn C hn2 hT hc root (keep := keep) (htop := htop)
      (hsingle := hsingle)).Admissible :=
  diagram_admissible hn2

end Reservations.Laminar
