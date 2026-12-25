import Reservations.FullConnected
import Reservations.OnFlowsPrice

/-!
# Nesting and the virtual-tree properties of the full threshold diagram

The original cells of the threshold diagram are the lifted sides of the links: the two
children of a region for a paid link, and the two cities for a free link. All are members
of the band family, which is laminar, so original cells that meet are nested
(`Diagram.Nested`).

A child of the owner of a link that meets one of its sides lies inside that side
(`full_union`). The children inside a side are connected by virtual edges between children
inside the side, by the induction of `conn_cell` restricted to a union of children
(`conn_cell_in`). The designated heads form the virtual edges by definition. Together this
is `Diagram.Virtual`.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid
open scoped Classical
set_option maxHeartbeats 4000000

section General
variable {n : ℕ} {L : Family n} {count : ℕ}
  {root : Fin n} {heads : Fin count → Heads L} {labels : Fin count → Finset (Label n)}

theorem lift_meet {A B : Finset (Fin n)} {y : Fin (n+1)} (hA : y ∈ Family.lift A)
    (hB : y ∈ Family.lift B) : (A ∩ B).Nonempty := by
  obtain ⟨v,hv,rfl⟩ := Family.mem_lift.mp hA
  obtain ⟨w,hw,e⟩ := Family.mem_lift.mp hB
  rw [Fin.castSucc_inj] at e
  subst e
  exact ⟨w,mem_inter.mpr ⟨hv,hw⟩⟩

/-- Original cells that are members of one laminar family are nested. -/
theorem diagram_nested (hn2 : 2 ≤ n) {connected internal original}
    (lam : ∀ i b k a, (heads i).side b ⊆ (heads k).side a ∨ (heads k).side a ⊆ (heads i).side b ∨
      Disjoint ((heads i).side b) ((heads k).side a)) :
    (diagram root heads labels hn2 connected internal original).Nested := by
  intro i b k a y hy hy'
  have hy1 : y ∈ Family.lift ((heads i).side b) := hy
  have hy2 : y ∈ Family.lift ((heads k).side a) := hy'
  rcases lam i b k a with h|h|h
  · exact .inl (Finset.coe_subset.mpr (Family.lift_sub.mpr h))
  · exact .inr (Finset.coe_subset.mpr (Family.lift_sub.mpr h))
  · obtain ⟨w,hw⟩ := lift_meet hy1 hy2
    exact absurd (mem_inter.mp hw).2 (disjoint_left.mp h (mem_inter.mp hw).1)

/-- The virtual-tree properties of the threshold diagram, from two properties of the heads:
a child of the owner meeting a side lies in it, and the children inside a side are connected
by virtual edges between children inside it. -/
theorem diagram_virtual (hn2 : 2 ≤ n) {connected internal original}
    (union : ∀ i b (e : L.Node), e ∈ L.children (heads i).owner →
      (e.val ∩ (heads i).side b).Nonempty → e.val ⊆ (heads i).side b)
    (linked : ∀ i b (e₁ e₂ : L.Child (heads i).owner), e₁.val.val ⊆ (heads i).side b →
      e₂.val.val ⊆ (heads i).side b →
      Relation.ReflTransGen (fun a e => virtualAdj heads (heads i).owner a e ∧
        e.val.val ⊆ (heads i).side b) e₁ e₂) :
    (diagram root heads labels hn2 connected internal original).Virtual where
  edge i b := ⟨i,rfl,b,((diagram root heads labels hn2 connected internal original).child i b).choose_spec,
    ((diagram root heads labels hn2 connected internal original).child i (!b)).choose_spec⟩
  union i b e u hu hr v hv := by
    have hu' : u ∈ Family.lift e.val.val := hu
    have hr' : u ∈ Family.lift ((heads i).side b) := hr
    have sub := union i b e.val e.2 (lift_meet hu' hr')
    exact Finset.mem_coe.mpr (Family.lift_sub.mpr sub hv)
  linked i b e₁ e₂ h₁ h₂ := by
    have s₁ : e₁.val.val ⊆ (heads i).side b :=
      Family.lift_sub.mp fun y hy => Finset.mem_coe.mp (h₁ y hy)
    have s₂ : e₂.val.val ⊆ (heads i).side b :=
      Family.lift_sub.mp fun y hy => Finset.mem_coe.mp (h₂ y hy)
    refine Relation.ReflTransGen.mono (fun a e h => ⟨h.1,fun v hv => ?_⟩) _ _
      (linked i b e₁ e₂ s₁ s₂)
    exact Finset.mem_coe.mpr (Family.lift_sub.mpr h.2 hv)

end General

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}

theorem least_congr (S S' : Finset (Fin n)) (e : S = S') (hS : S.Nonempty) (hS' : S'.Nonempty) :
    (Ret d hn keep htop hsingle).least S hS = (Ret d hn keep htop hsingle).least S' hS' := by
  subst e
  rfl

/-- A child of the owner of a paid link meeting one of its sides lies in that side. -/
theorem paid_union (a : Adjacency d) (b : Bool) (e : (Ret d hn keep htop hsingle).Node)
    (he : e ∈ (Ret d hn keep htop hsingle).children
      (paidHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) a).owner)
    (hm : (e.val ∩
      (paidHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) a).side b).Nonempty) :
    e.val ⊆ (paidHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) a).side b := by
  obtain ⟨s0,s1⟩ := paidHeads_spec d hn (keep := keep) (htop := htop) (hsingle := hsingle) a
  rw [paidHeads_owner] at he
  have lam : ∀ (A : Finset (Fin n)), A ∈ (ofBands d hn).sets →
      ∀ q : (Ret d hn keep htop hsingle).Node, q.val ⊆ A ∨ A ⊆ q.val ∨ Disjoint q.val A :=
    fun A hA q => (ofBands d hn).laminar _ ((Family.mem_restrict _).mp q.2).1 _ hA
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

/-- A child of the owner of a free link meeting one of its two cities is that city. -/
theorem free_union (hT : IsKruskal (-c) T) (k : Fin (zeroEdges c T).card) (b : Bool)
    (e : (Ret d hn keep htop hsingle).Node)
    (he : e ∈ (Ret d hn keep htop hsingle).children
      (freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).owner)
    (hm : (e.val ∩
      (freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).side b).Nonempty) :
    e.val ⊆ (freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).side b := by
  obtain ⟨s0,s1⟩ := freeHeads_spec d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k
  rw [freeHeads_owner] at he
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

variable (C : ChildTrees d)

/-- Every side of a link of the full prescription is a member of the band family. -/
theorem full_side_mem (hT : IsKruskal (-c) T)
    (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (b : Bool) :
    (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT i).side b ∈
      (ofBands d hn).sets := by
  induction i using Fin.addCases with
  | left j =>
    unfold fullHeads
    rw [Fin.addCases_left]
    obtain ⟨s0,s1⟩ := paidHeads_spec d hn (keep := keep) (htop := htop) (hsingle := hsingle)
      (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
    cases b
    · rw [s0]
      exact (mem_ofBands d hn).mpr (.inl ⟨_,(Region.mem_children _).mp (Adjacency.left _) |>.1⟩)
    · rw [s1]
      exact (mem_ofBands d hn).mpr (.inl ⟨_,(Region.mem_children _).mp (Adjacency.right _) |>.1⟩)
  | right k =>
    unfold fullHeads
    rw [Fin.addCases_right]
    obtain ⟨s0,s1⟩ := freeHeads_spec d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k
    cases b
    · rw [s0]
      exact (mem_ofBands d hn).mpr (.inr (.inr ⟨_,rfl⟩))
    · rw [s1]
      exact (mem_ofBands d hn).mpr (.inr (.inr ⟨_,rfl⟩))

/-- A child of the owner of a link of the full prescription meeting one of its sides lies in
that side. -/
theorem full_union (hT : IsKruskal (-c) T)
    (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (b : Bool)
    (e : (Ret d hn keep htop hsingle).Node)
    (he : e ∈ (Ret d hn keep htop hsingle).children
      (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT i).owner)
    (hm : (e.val ∩
      (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT i).side b).Nonempty) :
    e.val ⊆ (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT i).side b := by
  induction i using Fin.addCases with
  | left j =>
    unfold fullHeads at he hm ⊢
    rw [Fin.addCases_left] at he hm ⊢
    exact paid_union hn _ b e he hm
  | right k =>
    unfold fullHeads at he hm ⊢
    rw [Fin.addCases_right] at he hm ⊢
    exact free_union hn hT k b e he hm

/-- `conn_cell` inside a union `Z` of children of `p`: the children of `p` meeting a band cell
`K ⊆ Z` are connected by virtual edges between children inside `Z`. -/
theorem conn_cell_in (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (p : (Ret d hn keep htop hsingle).Node) (Z : Finset (Fin n))
    (hZ : ∀ dd : (Ret d hn keep htop hsingle).Child p, (dd.val.val ∩ Z).Nonempty →
      dd.val.val ⊆ Z) :
    ∀ (i : ℤ) (K : Finset (Fin n)), d.Cell i K → K ⊆ p.val → K ⊆ Z →
      ∀ d₁ d₂ : (Ret d hn keep htop hsingle).Child p, (d₁.val.val ∩ K).Nonempty →
        (d₂.val.val ∩ K).Nonempty →
        Relation.ReflTransGen (fun a e => virtualAdj (fullHeads d hn (keep := keep)
          (htop := htop) (hsingle := hsingle) C hT) p a e ∧ a.val.val ⊆ Z ∧ e.val.val ⊆ Z)
          d₁ d₂ := by
  set heads := fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT with hheads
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

/-- The children of the owner inside a side of a link are connected by virtual edges between
children inside the side. -/
theorem full_linked (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (b : Bool)
    (e₁ e₂ : (Ret d hn keep htop hsingle).Child
      (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT i).owner)
    (h₁ : e₁.val.val ⊆
      (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT i).side b)
    (h₂ : e₂.val.val ⊆
      (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT i).side b) :
    Relation.ReflTransGen (fun a e => virtualAdj (fullHeads d hn (keep := keep) (htop := htop)
      (hsingle := hsingle) C hT)
      (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT i).owner a e ∧
      e.val.val ⊆
        (fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT i).side b)
      e₁ e₂ := by
  obtain ⟨w₁,hw₁⟩ := (Ret d hn keep htop hsingle).ne _ e₁.val.2
  obtain ⟨w₂,hw₂⟩ := (Ret d hn keep htop hsingle).ne _ e₂.val.2
  by_cases h1 : ((fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT i).side
      b).card ≤ 1
  · have : w₁ = w₂ := card_le_one.mp h1 _ (h₁ hw₁) _ (h₂ hw₂)
    subst this
    obtain rfl := child_eq hn hw₁ hw₂
    exact .refl
  · obtain ⟨j,hj⟩ : ∃ j, d.Cell j
        ((fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT i).side b) := by
      rcases (mem_ofBands d hn).mp (full_side_mem hn C hT i b) with h|h|⟨v,hv⟩
      · exact h
      · rw [h]
        exact cell_univ hn
      · exact absurd (by rw [hv,card_singleton]) h1
    have path := conn_cell_in hn C hT hc _ _
      (fun dd hdd => full_union hn C hT i b dd.val dd.2 hdd) j _ hj
      ((fullHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) C hT i).within b)
      subset_rfl e₁ e₂ ⟨w₁,mem_inter.mpr ⟨hw₁,h₁ hw₁⟩⟩ ⟨w₂,mem_inter.mpr ⟨hw₂,h₂ hw₂⟩⟩
    exact Relation.ReflTransGen.mono (fun a e h => ⟨h.1,h.2.2⟩) _ _ path

/-- The full threshold diagram is nested. -/
theorem fullDiagram_nested (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (root : Fin n) :
    (fullDiagram hn C hn2 hT hc root (keep := keep) (htop := htop) (hsingle := hsingle)).Nested :=
  diagram_nested hn2 fun i b k a =>
    (ofBands d hn).laminar _ (full_side_mem hn C hT i b) _ (full_side_mem hn C hT k a)

/-- The full threshold diagram has the virtual-tree properties. -/
theorem fullDiagram_virtual (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (hc : IsMetric c)
    (root : Fin n) :
    (fullDiagram hn C hn2 hT hc root (keep := keep) (htop := htop) (hsingle := hsingle)).Virtual :=
  diagram_virtual hn2 (fun i b e he hm => full_union hn C hT i b e he hm)
    (fun i b e₁ e₂ h₁ h₂ => full_linked hn C hT hc i b e₁ e₂ h₁ h₂)

end Reservations.Laminar
