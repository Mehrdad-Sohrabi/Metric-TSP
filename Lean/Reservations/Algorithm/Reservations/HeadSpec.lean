import Reservations.FullPrices

/-!
# The threshold diagram for any choice of designated heads

The threshold diagram of `FullConnected` puts the designated heads of a paid link at the ends of
its cheapest label. Everything except the completion labels depends on the heads only through
the sides and owners of the links (`HeadSpec`). This file re-proves the connectivity, internal,
original, nesting and virtual-tree facts for any heads with `HeadSpec`, so that the paper's
choice of heads (`PaperHeads`) can be used.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
variable (C : ChildTrees d)

/-- The facts about sides and owners of the links that the threshold diagram uses. The sides of
a paid link are the two children of its region, and its owner is the least member containing
them. The sides of a free link are its two cities. -/
structure HeadSpec (heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) →
    Heads (Ret d hn keep htop hsingle)) : Prop where
  paid : ∀ (R : d.Region) (e : ↥(C.tree R)),
    (heads (Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,e⟩))).side false =
      (C.adj R e).U ∧
    (heads (Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,e⟩))).side true =
      (C.adj R e).V ∧
    (heads (Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,e⟩))).owner =
      (Ret d hn keep htop hsingle).least ((C.adj R e).U ∪ (C.adj R e).V)
        (((C.adj R e).parent.mem_children.mp (C.adj R e).left).1.nonempty.mono subset_union_left)
  free : ∀ k : Fin (zeroEdges c T).card,
    (heads (Fin.natAdd (Fintype.card C.Edge) k)).side false =
      {((zeroEdges c T).equivFin.symm k).val.out.1} ∧
    (heads (Fin.natAdd (Fintype.card C.Edge) k)).side true =
      {((zeroEdges c T).equivFin.symm k).val.out.2} ∧
    (heads (Fin.natAdd (Fintype.card C.Edge) k)).owner = (Ret d hn keep htop hsingle).least
      ({((zeroEdges c T).equivFin.symm k).val.out.1} ∪ {((zeroEdges c T).equivFin.symm k).val.out.2})
      ((singleton_nonempty _).mono subset_union_left)

/-- The existing heads at the cheapest labels satisfy `HeadSpec`. -/
theorem fullHeads_spec (hT : IsKruskal (-c) T) :
    HeadSpec hn C (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT) where
  paid R e := by
    have eq : fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT
        (Fin.castAdd _ (Fintype.equivFin C.Edge ⟨R,e⟩)) = paidHeads d hn (C.adj R e) := by
      unfold fullHeads
      rw [Fin.addCases_left,Equiv.symm_apply_apply]
    rw [eq]
    exact ⟨(paidHeads_spec d hn (C.adj R e)).1,(paidHeads_spec d hn (C.adj R e)).2,
      paidHeads_owner d hn (C.adj R e)⟩
  free k := by
    have eq : fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT
        (Fin.natAdd _ k) = freeHeads d hn hT k := by
      unfold fullHeads
      rw [Fin.addCases_right]
    rw [eq]
    exact ⟨(freeHeads_spec d hn hT k).1,(freeHeads_spec d hn hT k).2,freeHeads_owner d hn hT k⟩

variable {C} {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) →
  Heads (Ret d hn keep htop hsingle)}

/-- `HeadSpec.paid` at an index of a paid link. -/
theorem HeadSpec.paid_at (hs : HeadSpec hn C heads) (j : Fin (Fintype.card C.Edge)) :
    (heads (Fin.castAdd (zeroEdges c T).card j)).side false =
      (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2).U ∧
    (heads (Fin.castAdd (zeroEdges c T).card j)).side true =
      (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2).V ∧
    (heads (Fin.castAdd (zeroEdges c T).card j)).owner =
      (Ret d hn keep htop hsingle).least
        ((C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2).U ∪
          (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2).V)
        (((C.adj ((Fintype.equivFin C.Edge).symm j).1
          ((Fintype.equivFin C.Edge).symm j).2).parent.mem_children.mp
          (C.adj ((Fintype.equivFin C.Edge).symm j).1
            ((Fintype.equivFin C.Edge).symm j).2).left).1.nonempty.mono subset_union_left) := by
  have h := hs.paid ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2
  simp only [Sigma.eta,Equiv.apply_symm_apply] at h
  exact h

/-- `conn_cell_in` for any heads with the side and owner facts of `HeadSpec`. -/
theorem conn_gen (hs : HeadSpec hn C heads) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (p : (Ret d hn keep htop hsingle).Node) (Z : Finset (Fin n))
    (hZ : ∀ dd : (Ret d hn keep htop hsingle).Child p, (dd.val.val ∩ Z).Nonempty →
      dd.val.val ⊆ Z) :
    ∀ (i : ℤ) (K : Finset (Fin n)), d.Cell i K → K ⊆ p.val → K ⊆ Z →
      ∀ d₁ d₂ : (Ret d hn keep htop hsingle).Child p, (d₁.val.val ∩ K).Nonempty →
        (d₂.val.val ∩ K).Nonempty →
        Relation.ReflTransGen (fun a e => virtualAdj heads p a e ∧ a.val.val ⊆ Z ∧
          e.val.val ⊆ Z) d₁ d₂ := by
  set Rel := Relation.ReflTransGen (fun a e => virtualAdj heads p a e ∧ a.val.val ⊆ Z ∧
    e.val.val ⊆ Z) with hRel
  have rsymm : ∀ a b, Rel a b → Rel b a := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact .head ⟨virtualAdj_symm hbc.1,hbc.2.2,hbc.2.1⟩ ih
  have rtrans : ∀ a b c, Rel a b → Rel b c → Rel a c := fun a b c h h' => h.trans h'
  suffices key : ∀ m, ∀ (i : ℤ) (K : Finset (Fin n)), d.Cell i K → K ⊆ p.val → K ⊆ Z →
      K.card = m → ∀ d₁ d₂ : (Ret d hn keep htop hsingle).Child p,
        (d₁.val.val ∩ K).Nonempty → (d₂.val.val ∩ K).Nonempty → Rel d₁ d₂ by
    intro i K hK hKp hKZ d₁ d₂ h₁ h₂
    exact key _ i K hK hKp hKZ rfl d₁ d₂ h₁ h₂
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i K hK hKp hKZ hm d₁ d₂ h₁ h₂
  have inZ : ∀ dd : (Ret d hn keep htop hsingle).Child p, (dd.val.val ∩ K).Nonempty →
      dd.val.val ⊆ Z := by
    intro dd h
    obtain ⟨w,hw⟩ := h
    exact hZ dd ⟨w,mem_inter.mpr ⟨(mem_inter.mp hw).1,hKZ (mem_inter.mp hw).2⟩⟩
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
      ih _ (small a) R.level (R.kid a) (hkidc a) ((hkid a).trans hKp) ((hkid a).trans hKZ) rfl
        x y hx hy
    have meetK : ∀ (dd : (Ret d hn keep htop hsingle).Child p) a,
        (dd.val.val ∩ R.kid a).Nonempty → (dd.val.val ∩ K).Nonempty := by
      intro dd a h
      obtain ⟨w,hw⟩ := h
      exact ⟨w,mem_inter.mpr ⟨(mem_inter.mp hw).1,hkid a (mem_inter.mp hw).2⟩⟩
    have hE : ∀ a b, s(a,b) ∈ C.tree R → ∃ x ∈ M a, ∃ y ∈ M b, Rel x y := by
      intro a b hab
      let e : ↥(C.tree R) := ⟨s(a,b),hab⟩
      let k := Fin.castAdd (zeroEdges c T).card (Fintype.equivFin C.Edge ⟨R,e⟩)
      obtain ⟨s0,s1,ho⟩ : (heads k).side false = (C.adj R e).U ∧
          (heads k).side true = (C.adj R e).V ∧
          (heads k).owner = (Ret d hn keep htop hsingle).least ((C.adj R e).U ∪ (C.adj R e).V)
            (((C.adj R e).parent.mem_children.mp (C.adj R e).left).1.nonempty.mono
              subset_union_left) := hs.paid R e
      have ends := C.ends_mk R e
      have hU : (C.adj R e).U ⊆ p.val := (hkid _).trans hKp
      have hV : (C.adj R e).V ⊆ p.val := (hkid _).trans hKp
      have hne : ((C.adj R e).U ∪ (C.adj R e).V).Nonempty :=
        ((hkidc (C.ends R e).1).nonempty).mono subset_union_left
      rcases owner_or_child hn p hne (union_subset hU hV) with hop|⟨dd,hdd⟩
      · have ho' : (heads k).owner = p := by
          rw [ho]
          exact hop
        have hf := headChild_inside hn heads k ho' false
        have ht := headChild_inside hn heads k ho' true
        rw [s0] at hf
        rw [s1] at ht
        have nf : ((headChild hn heads k ho' false).val.val ∩ (C.adj R e).U).Nonempty := by
          obtain ⟨w,hw⟩ := (Ret d hn keep htop hsingle).ne _ (headChild hn heads k ho' false).val.2
          exact ⟨w,mem_inter.mpr ⟨hw,hf hw⟩⟩
        have nt : ((headChild hn heads k ho' true).val.val ∩ (C.adj R e).V).Nonempty := by
          obtain ⟨w,hw⟩ := (Ret d hn keep htop hsingle).ne _ (headChild hn heads k ho' true).val.2
          exact ⟨w,mem_inter.mpr ⟨hw,ht hw⟩⟩
        have zf := inZ _ (meetK _ _ nf)
        have zt := inZ _ (meetK _ _ nt)
        have adj : Rel (headChild hn heads k ho' false) (headChild hn heads k ho' true) :=
          Relation.ReflTransGen.single ⟨headChild_adj hn heads k ho',zf,zt⟩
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
      set k' := (zeroEdges c T).equivFin ⟨s(a.val,b.val),mem⟩
      obtain ⟨s0,s1,ho⟩ : (heads k).side false = {((zeroEdges c T).equivFin.symm k').val.out.1} ∧
          (heads k).side true = {((zeroEdges c T).equivFin.symm k').val.out.2} ∧
          (heads k).owner = (Ret d hn keep htop hsingle).least
            ({((zeroEdges c T).equivFin.symm k').val.out.1} ∪
              {((zeroEdges c T).equivFin.symm k').val.out.2})
            ((singleton_nonempty _).mono subset_union_left) := hs.free k'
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
          rw [ho]
          exact hop
        have hf := headChild_inside hn heads k ho' false
        have ht := headChild_inside hn heads k ho' true
        rw [s0] at hf
        rw [s1] at ht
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
        have zf := inZ _ ⟨a',mem_inter.mpr ⟨af,ha'.1⟩⟩
        have zt := inZ _ ⟨b',mem_inter.mpr ⟨bt,ha'.2⟩⟩
        have adj : Rel (headChild hn heads k ho' false) (headChild hn heads k ho' true) :=
          Relation.ReflTransGen.single ⟨headChild_adj hn heads k ho',zf,zt⟩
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

/-- The virtual edges connect the children of every node, for any heads with `HeadSpec`. -/
theorem connected_gen (hs : HeadSpec hn C heads) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (p : (Ret d hn keep htop hsingle).Node) (d₁ d₂ : (Ret d hn keep htop hsingle).Child p) :
    Relation.ReflTransGen (virtualAdj heads p) d₁ d₂ := by
  have sub : ∀ dd : (Ret d hn keep htop hsingle).Child p, dd.val.val ⊆ p.val := fun dd =>
    (Finset.ssubset_iff_subset_ne.mp ((Ret d hn keep htop hsingle).lt_iff.mp
      ((Ret d hn keep htop hsingle).mem_children.mp dd.2).1)).1
  have meets : ∀ (K : Finset (Fin n)), p.val ⊆ K →
      ∀ dd : (Ret d hn keep htop hsingle).Child p, (dd.val.val ∩ K).Nonempty := by
    intro K hK dd
    obtain ⟨w,hw⟩ := (Ret d hn keep htop hsingle).ne _ dd.val.2
    exact ⟨w,mem_inter.mpr ⟨hw,hK (sub dd hw)⟩⟩
  have hZ : ∀ dd : (Ret d hn keep htop hsingle).Child p, (dd.val.val ∩ p.val).Nonempty →
      dd.val.val ⊆ p.val := fun dd _ => sub dd
  have drop : ∀ {a b}, Relation.ReflTransGen (fun a e => virtualAdj heads p a e ∧
      a.val.val ⊆ p.val ∧ e.val.val ⊆ p.val) a b → Relation.ReflTransGen (virtualAdj heads p) a b :=
    fun h => Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ h
  have hp := ((Family.mem_restrict (ofBands d hn)).mp p.2).1
  rcases (mem_ofBands d hn).mp hp with ⟨i,hi⟩|hu|⟨v,hv⟩
  · exact drop (conn_gen hn hs hT hc p p.val hZ i p.val hi subset_rfl subset_rfl d₁ d₂
      (meets _ subset_rfl d₁) (meets _ subset_rfl d₂))
  · obtain ⟨i,hi⟩ := cell_univ (d := d) hn
    exact drop (conn_gen hn hs hT hc p p.val hZ i univ hi (by rw [hu]) (by rw [hu]) d₁ d₂
      (meets _ (by rw [hu]) d₁) (meets _ (by rw [hu]) d₂))
  · exfalso
    have lt := (Ret d hn keep htop hsingle).lt_iff.mp
      ((Ret d hn keep htop hsingle).mem_children.mp d₁.2).1
    rw [hv] at lt
    obtain ⟨w,hw⟩ := (Ret d hn keep htop hsingle).ne _ d₁.val.2
    obtain ⟨hsb,hne⟩ := Finset.ssubset_iff_subset_ne.mp lt
    rcases Finset.subset_singleton_iff.mp hsb with h|h
    · rw [h] at hw
      exact absurd hw (Finset.notMem_empty w)
    · exact hne h

/-- Every side is a member of the band family. -/
theorem spec_side_mem (hs : HeadSpec hn C heads)
    (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (b : Bool) :
    (heads i).side b ∈ (ofBands d hn).sets := by
  induction i using Fin.addCases with
  | left j =>
    obtain ⟨s0,s1,_⟩ := hs.paid_at hn j
    cases b
    · rw [s0]
      exact (mem_ofBands d hn).mpr (.inl ⟨_,(Region.mem_children _).mp (Adjacency.left _) |>.1⟩)
    · rw [s1]
      exact (mem_ofBands d hn).mpr (.inl ⟨_,(Region.mem_children _).mp (Adjacency.right _) |>.1⟩)
  | right k =>
    obtain ⟨s0,s1,_⟩ := hs.free k
    cases b
    · rw [s0]
      exact (mem_ofBands d hn).mpr (.inr (.inr ⟨_,rfl⟩))
    · rw [s1]
      exact (mem_ofBands d hn).mpr (.inr (.inr ⟨_,rfl⟩))

/-- A child of the owner meeting a side lies in it, for any heads with `HeadSpec`. -/
theorem spec_union (hs : HeadSpec hn C heads) (hT : IsKruskal (-c) T)
    (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (b : Bool)
    (e : (Ret d hn keep htop hsingle).Node)
    (he : e ∈ (Ret d hn keep htop hsingle).children (heads i).owner)
    (hm : (e.val ∩ (heads i).side b).Nonempty) : e.val ⊆ (heads i).side b := by
  have lam : ∀ (A : Finset (Fin n)), A ∈ (ofBands d hn).sets →
      ∀ q : (Ret d hn keep htop hsingle).Node, q.val ⊆ A ∨ A ⊆ q.val ∨ Disjoint q.val A :=
    fun A hA q => (ofBands d hn).laminar _ ((Family.mem_restrict _).mp q.2).1 _ hA
  induction i using Fin.addCases with
  | left j =>
    obtain ⟨s0,s1,ho⟩ := hs.paid_at hn j
    set a := C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2
    rw [ho] at he
    have hUm : a.U ∈ (ofBands d hn).sets :=
      (mem_ofBands d hn).mpr (.inl ⟨a.parent.level,(a.parent.mem_children.mp a.left).1⟩)
    have hVm : a.V ∈ (ofBands d hn).sets :=
      (mem_ofBands d hn).mpr (.inl ⟨a.parent.level,(a.parent.mem_children.mp a.right).1⟩)
    cases b
    · rw [s0] at hm ⊢
      exact (Ret d hn keep htop hsingle).child_inside (B := a.V) (lam _ hUm)
        (fun q lt => above_child_restrict d hn a.parent a.left a.right q lt) _ he hm
    · rw [s1] at hm ⊢
      have hVU : (a.V ∪ a.U).Nonempty :=
        (a.parent.mem_children.mp a.right).1.nonempty.mono subset_union_left
      rw [least_congr hn _ (a.V ∪ a.U) (union_comm _ _) _ hVU] at he
      exact (Ret d hn keep htop hsingle).child_inside (B := a.U) (lam _ hVm)
        (fun q lt => above_child_restrict d hn a.parent a.right a.left q lt) _ he hm
  | right k =>
    obtain ⟨s0,s1,ho⟩ := hs.free k
    rw [ho] at he
    obtain ⟨huv,hz⟩ := zero_edge hT k
    have lamS : ∀ (w : Fin n) (q : (Ret d hn keep htop hsingle).Node),
        q.val ⊆ {w} ∨ {w} ⊆ q.val ∨ Disjoint q.val {w} := by
      intro w q
      by_cases h : w ∈ q.val
      · exact .inr (.inl (singleton_subset_iff.mpr h))
      · exact .inr (.inr (disjoint_singleton_right.mpr h))
    have above : ∀ {a b : Fin n}, a ≠ b → c s(a,b) = 0 → ∀ q : (Ret d hn keep htop hsingle).Node,
        ({a} : Finset (Fin n)) ⊂ q.val → ({b} : Finset (Fin n)) ⊆ q.val :=
      fun hab hz q lt => above_free d hn hab hz ((Family.mem_restrict _).mp q.2).1 lt
    cases b
    · rw [s0] at hm ⊢
      exact (Ret d hn keep htop hsingle).child_inside (lamS _) (above huv hz) _ he hm
    · rw [s1] at hm ⊢
      have hz' : c s(((zeroEdges c T).equivFin.symm k).val.out.2,
          ((zeroEdges c T).equivFin.symm k).val.out.1) = 0 := by
        rw [Sym2.eq_swap]
        exact hz
      rw [least_congr hn _ _ (union_comm _ _) _ ((singleton_nonempty _).mono subset_union_left)]
        at he
      exact (Ret d hn keep htop hsingle).child_inside (lamS _) (above (Ne.symm huv) hz') _ he hm

/-- The children inside a side are connected by virtual edges between children inside the side,
for any heads with `HeadSpec`. -/
theorem linked_gen (hs : HeadSpec hn C heads) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (b : Bool)
    (e₁ e₂ : (Ret d hn keep htop hsingle).Child (heads i).owner)
    (h₁ : e₁.val.val ⊆ (heads i).side b) (h₂ : e₂.val.val ⊆ (heads i).side b) :
    Relation.ReflTransGen (fun a e => virtualAdj heads (heads i).owner a e ∧
      e.val.val ⊆ (heads i).side b) e₁ e₂ := by
  obtain ⟨w₁,hw₁⟩ := (Ret d hn keep htop hsingle).ne _ e₁.val.2
  obtain ⟨w₂,hw₂⟩ := (Ret d hn keep htop hsingle).ne _ e₂.val.2
  by_cases h1 : ((heads i).side b).card ≤ 1
  · have : w₁ = w₂ := card_le_one.mp h1 _ (h₁ hw₁) _ (h₂ hw₂)
    subst this
    obtain rfl := child_eq hn hw₁ hw₂
    exact .refl
  · obtain ⟨j,hj⟩ : ∃ j, d.Cell j ((heads i).side b) := by
      rcases (mem_ofBands d hn).mp (spec_side_mem hn hs i b) with h|h|⟨v,hv⟩
      · exact h
      · rw [h]
        exact cell_univ hn
      · exact absurd (by rw [hv,card_singleton]) h1
    have path := conn_gen hn hs hT hc _ _
      (fun dd hdd => spec_union hn hs hT i b dd.val dd.2 hdd) j _ hj ((heads i).within b)
      subset_rfl e₁ e₂ ⟨w₁,mem_inter.mpr ⟨hw₁,h₁ hw₁⟩⟩ ⟨w₂,mem_inter.mpr ⟨hw₂,h₂ hw₂⟩⟩
    exact Relation.ReflTransGen.mono (fun a e h => ⟨h.1,h.2.2⟩) _ _ path

variable (root : Fin n) (labels : Fin (Fintype.card C.Edge + (zeroEdges c T).card) →
  Finset (Label n))

/-- Child-tree adjacencies link their two children in the offer, for any heads with
`HeadSpec`. -/
theorem paid_links_gen (hs : HeadSpec hn C heads) (R : d.Region) (e : ↥(C.tree R)) :
    ∃ k, (offer root heads labels).Links k
      ↑(Family.lift (R.kid (C.ends R e).1)) ↑(Family.lift (R.kid (C.ends R e).2)) := by
  refine ⟨Fin.castAdd _ (Fintype.equivFin C.Edge ⟨R,e⟩),?_⟩
  have h := offer_links (root := root) (heads := heads) (labels := labels)
    (Fin.castAdd _ (Fintype.equivFin C.Edge ⟨R,e⟩))
  obtain ⟨s0,s1,_⟩ := hs.paid R e
  rw [s0,s1] at h
  exact h

/-- Zero-cost Kruskal edges link their two cities in the offer, for any heads with `HeadSpec`. -/
theorem free_links_gen (hs : HeadSpec hn C heads) (u v : Fin n) (hm : s(u,v) ∈ T)
    (hz : c s(u,v) = 0) (_huv : u ≠ v) :
    ∃ k, (offer root heads labels).Links k ↑(Family.lift {u}) ↑(Family.lift {v}) := by
  have mem : s(u,v) ∈ zeroEdges c T := mem_filter.mpr ⟨hm,hz⟩
  set k := (zeroEdges c T).equivFin ⟨s(u,v),mem⟩
  refine ⟨Fin.natAdd _ k,?_⟩
  have h := offer_links (root := root) (heads := heads) (labels := labels) (Fin.natAdd _ k)
  obtain ⟨s0,s1,_⟩ := hs.free k
  rw [s0,s1] at h
  have hk : ((zeroEdges c T).equivFin.symm k).val = s(u,v) := by
    simp [k]
  have out : s(((zeroEdges c T).equivFin.symm k).val.out.1,
      ((zeroEdges c T).equivFin.symm k).val.out.2) = s(u,v) := by
    rw [← hk]
    exact Quot.out_eq _
  rcases Sym2.eq_iff.mp out with ⟨e1,e2⟩|⟨e1,e2⟩
  · rw [e1,e2] at h
    exact h
  · rw [e1,e2] at h
    exact h.symm

theorem joined_member_gen (hs : HeadSpec hn C heads) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    {A : Finset (Fin n)} (hA : A ∈ (ofBands d hn).sets) (hne : A ≠ univ) :
    (offer root heads labels).Joined ↑(Family.lift A) := by
  rcases (mem_ofBands d hn).mp hA with ⟨i,hi⟩|h|⟨v,rfl⟩
  · exact joined_cell _ C hT hc (paid_links_gen hn root labels hs)
      (free_links_gen hn root labels hs) hi
  · exact (hne h).elim
  · rw [lift_coe_singleton]
    exact .singleton _

theorem original_gen (hs : HeadSpec hn C heads) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (b : Bool) :
    (offer root heads labels).Joined ↑(Family.lift ((heads i).side b)) := by
  refine joined_member_gen hn root labels hs hT hc (spec_side_mem hn hs i b) fun h => ?_
  have sub := (heads i).within b
  rw [h] at sub
  obtain ⟨w,hw⟩ := (heads i).side (!b) |>.eq_empty_or_nonempty.resolve_left (by
    intro he
    have := (heads i).inside (!b)
    obtain ⟨y,hy⟩ := (Ret d hn keep htop hsingle).ne _ ((heads i).head (!b)).2
    have := this hy
    rw [he] at this
    exact Finset.notMem_empty y this)
  have hw' : w ∈ (heads i).side b := by
    rw [h]
    exact mem_univ w
  cases b
  · exact disjoint_left.mp (heads i).apart hw' hw
  · exact disjoint_left.mp (heads i).apart hw hw'

theorem internal_gen (hs : HeadSpec hn C heads) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (p : (Ret d hn keep htop hsingle).Node) (dd : (Ret d hn keep htop hsingle).Child p) :
    (offer root heads labels).Joined
      {y | (Ret d hn keep htop hsingle).cells.locate p y = some dd} := by
  have eq : {y | (Ret d hn keep htop hsingle).cells.locate p y = some dd} =
      ↑(Family.lift dd.val.val) := by
    ext y
    exact (Ret d hn keep htop hsingle).found p y dd
  rw [eq]
  have hmem : dd.val.val ∈ (ofBands d hn).sets :=
    ((Family.mem_restrict _).mp dd.val.2).1
  have hne : dd.val.val ≠ univ := by
    intro h
    have lt := ((Ret d hn keep htop hsingle).mem_children.mp dd.2).1
    have := (Family.lt_iff _).mp lt
    rw [h] at this
    exact this.2 (subset_univ _)
  exact joined_member_gen hn root labels hs hT hc hmem hne

/-- The threshold diagram for any heads with `HeadSpec`. -/
def diagramWith (hs : HeadSpec hn C heads) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
    (hc : IsMetric c) : Diagram (offer root heads labels) (Ret d hn keep htop hsingle).cells :=
  diagram root heads labels hn2 (fun p d₁ d₂ => connected_gen hn hs hT hc p d₁ d₂)
    (internal_gen hn root labels hs hT hc) (original_gen hn root labels hs hT hc)

theorem diagramWith_admissible (hs : HeadSpec hn C heads) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
    (hc : IsMetric c) : (diagramWith hn root labels hs hn2 hT hc).Admissible :=
  diagram_admissible hn2

theorem diagramWith_nested (hs : HeadSpec hn C heads) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
    (hc : IsMetric c) : (diagramWith hn root labels hs hn2 hT hc).Nested :=
  diagram_nested hn2 fun i b k a =>
    (ofBands d hn).laminar _ (spec_side_mem hn hs i b) _ (spec_side_mem hn hs k a)

theorem diagramWith_virtual (hs : HeadSpec hn C heads) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
    (hc : IsMetric c) : (diagramWith hn root labels hs hn2 hT hc).Virtual :=
  diagram_virtual hn2 (fun i b e he hm => spec_union hn hs hT i b e he hm)
    (fun i b e₁ e₂ h₁ h₂ => linked_gen hn hs hT hc i b e₁ e₂ h₁ h₂)

section Common
variable {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The original merger tree of the offer, for any heads with `HeadSpec`. -/
theorem spanning_gen (hs : HeadSpec hn C heads) (hT : IsKruskal (-c) T) :
    Original (offer root heads labels).buy ((C.fullPrescription T).links L hc hK).least
      Set.univ := by
  obtain ⟨i,hi⟩ := cell_univ (d := d) hn
  have h := original_cell (buy := (offer root heads labels).buy)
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
      obtain ⟨s0,s1,_⟩ := hs.paid R e
      rw [s0,s1] at h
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
      obtain ⟨s0,s1,_⟩ := hs.free k
      rw [s0,s1,coe_singleton,coe_singleton] at h
      have out : s(((zeroEdges c T).equivFin.symm k).val.out.1,
          ((zeroEdges c T).equivFin.symm k).val.out.2) = s(u,v) := by
        rw [← hk]
        exact Quot.out_eq _
      rcases Sym2.eq_iff.mp out with ⟨e1,e2⟩|⟨e1,e2⟩
      · rw [e1,e2] at h
        exact h
      · rw [e1,e2] at h
        exact joins_symm h

/-- Every column of the offer on the full labels is `Good`, for any heads. -/
theorem good_gen (hT : IsKruskal (-c) T) :
    ∀ j, ((offer root heads (fullLabels d C (T := T))).buy j).Good c
      ((C.fullPrescription T).links L hc hK).least := by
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

end Common

/-- The valid tests at each node of the threshold diagram for any heads. -/
def testsWith (hs : HeadSpec hn C heads) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (p : (Ret d hn keep htop hsingle).Node) :
    Finset (Test ((Ret d hn keep htop hsingle).Child p)) :=
  univ.filter fun X => X.Valid ((diagramWith hn root labels hs hn2 hT hc).adj p)

theorem all_with (hs : HeadSpec hn C heads) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
    (hc : IsMetric c) : ∀ p X, X ∈ testsWith hn root labels hs hn2 hT hc p ↔
      X.Valid ((diagramWith hn root labels hs hn2 hT hc).adj p) := by
  intro p X
  simp [testsWith]

end Reservations.Laminar
