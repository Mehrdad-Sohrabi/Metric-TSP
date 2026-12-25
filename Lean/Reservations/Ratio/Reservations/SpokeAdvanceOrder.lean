import Reservations.SpokeAdvanceRank

/-! A forest extension preserving every earlier prefix. A label may be
omitted only if the contacts and the retained labels no later than it
already span it. The comparison forest may contain further labels. -/
noncomputable section
namespace Reservations.Spokes
open SimpleGraph Finset Classical
set_option maxHeartbeats 1200000

private theorem propagate {V : Type} {G : SimpleGraph V} {x y : V}
    (path : G.Reachable x y) (P : V → Prop)
    (step : ∀ a b, G.Adj a b → (P a ↔ P b)) : P x ↔ P y := by
  obtain ⟨walk⟩ := path
  induction walk with
  | nil => rfl
  | cons e _ ih => exact (step _ _ e).trans ih

private theorem ordered_extension {V W : Type} [Finite W] [DecidableEq V]
    (point : V → W) (order : Sym2 V → ℕ) {F : SimpleGraph W} (tree : F.IsAcyclic)
    (A : Finset (Sym2 V)) :
    ∃ K ⊆ A, ∃ H : SimpleGraph W, H.IsAcyclic ∧
      H.edgeSet.ncard = F.edgeSet.ncard + K.card ∧
      (∀ u v, H.Adj u v → F.Adj u v ∨ ∃ a b, s(a,b) ∈ K ∧ u = point a ∧ v = point b) ∧
      ∀ a b, s(a,b) ∈ A → ∀ P : W → Prop,
        (∀ x y, F.Adj x y → (P x ↔ P y)) →
        (∀ x y, s(x,y) ∈ K → order s(x,y) ≤ order s(a,b) → (P (point x) ↔ P (point y))) →
        (P (point a) ↔ P (point b)) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with empty|ne
    · subst A
      exact ⟨∅,Subset.rfl,F,tree,by simp,fun _ _ h => .inl h,by simp⟩
    obtain ⟨e,he,last⟩ := exists_max_image A order ne
    obtain ⟨K,sub,H,ac,count,inside,span⟩ := ih _ (erase_ssubset he)
    induction e using Sym2.ind with
    | _ u v =>
      have incl := sub.trans (erase_subset _ _)
      by_cases path : H.Reachable (point u) (point v)
      · refine ⟨K,incl,H,ac,count,inside,?_⟩
        intro a b h P fixed use
        by_cases eq : s(a,b) = s(u,v)
        · have p := propagate path P (by
            intro x y adj
            rcases inside _ _ adj with f|⟨r,s,hk,rfl,rfl⟩
            · exact fixed _ _ f
            exact use _ _ hk (eq.symm ▸ last _ (incl hk)))
          rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact p
          exact p.symm
        exact span a b (mem_erase.mpr ⟨eq,h⟩) P fixed use
      have diff : point u ≠ point v := fun e => path (e ▸ Reachable.rfl)
      have fresh : s(point u,point v) ∉ H.edgeSet :=
        fun h => path (H.mem_edgeSet.mp h).reachable
      have off : s(u,v) ∉ K := fun h => (mem_erase.mp (sub h)).1 rfl
      refine ⟨insert s(u,v) K,insert_subset he incl,H ⊔ edge (point u) (point v),
        ac.sup_edge_of_not_reachable path,?_,?_,?_⟩
      · rw [edgeSet_sup,edgeSet_edge_of_ne diff,Set.union_singleton,
          Set.ncard_insert_of_notMem fresh,count,card_insert_of_notMem off,add_assoc]
      · intro a b h
        rw [sup_adj] at h
        rcases h with old|new
        · rcases inside _ _ old with f|⟨x,y,mem,rfl,rfl⟩
          · exact .inl f
          exact .inr ⟨x,y,mem_insert_of_mem mem,rfl,rfl⟩
        rcases ((edge_adj ..).mp new).1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact .inr ⟨u,v,mem_insert_self _ _,rfl,rfl⟩
        exact .inr ⟨v,u,by rw [Sym2.eq_swap]; exact mem_insert_self _ _,rfl,rfl⟩
      intro a b h P fixed use
      by_cases eq : s(a,b) = s(u,v)
      · exact use a b (mem_insert.mpr (.inl eq)) le_rfl
      exact span a b (mem_erase.mpr ⟨eq,h⟩) P fixed
        (fun x y hx => use _ _ (mem_insert_of_mem hx))

theorem ordered_refund {V W ι : Type} [Finite W] [DecidableEq V] [DecidableEq W]
    (low A : Finset (Sym2 V)) (point : V → W) (order : Sym2 V → ℕ)
    (p q : ι → V) (forest : SimpleGraph W) (F : Finset ι)
    (tree : forest.IsAcyclic)
    (labels : forest.edgeSet = ↑(F.image (fun a => s(point (p a),point (q a)))))
    (unique : Set.InjOn (fun a => s(point (p a),point (q a))) F)
    (same : ∀ x y, s(x,y) ∈ low → point x = point y)
    (closed : ∀ x y, point x = point y → (fromEdgeSet ↑low).Reachable x y) :
    ∃ K ⊆ A,
      (∀ (B : Finset (Sym2 V)) (R : Finset ι),
        (∀ a ∈ F, (fromEdgeSet ↑(low ∪ B)).Reachable (p a) (q a) ∨
          ∃ b ∈ R, point (q a) = point (q b) ∧
            (fromEdgeSet ↑(low ∪ B)).Reachable (p a) (p b)) →
        F.card + (K ∩ B).card ≤ R.card + B.card) ∧
      ∀ a b, s(a,b) ∈ A → ∀ P : V → Prop,
        (∀ x y, s(x,y) ∈ low → (P x ↔ P y)) →
        (∀ i ∈ F, P (p i) ↔ P (q i)) →
        (∀ x y, s(x,y) ∈ K → order s(x,y) ≤ order s(a,b) → (P x ↔ P y)) →
        (P a ↔ P b) := by
  obtain ⟨K,kept,H,ac,count,inside,span⟩ := ordered_extension point order tree A
  refine ⟨K,kept,?_,?_⟩
  · intro B R cover
    let E := B ∪ (K \ B)
    let label := fun i => s(point (p i),point (q i))
    let Z := R.image label ∪ E.image (Sym2.map point)
    let G : SimpleGraph W := fromEdgeSet ↑Z
    have link {x y} (h : s(x,y) ∈ E) : G.Reachable (point x) (point y) := by
      by_cases eq : point x = point y
      · rw [eq]
      exact Adj.reachable ⟨mem_union_right _ (mem_image_of_mem (Sym2.map point) h),eq⟩
    have travel {x y} (r : (fromEdgeSet ↑(low ∪ B)).Reachable x y) :
        G.Reachable (point x) (point y) := by
      obtain ⟨walk⟩ := r
      induction walk with
      | nil => exact .rfl
      | @cons a b c step _ ih =>
        rcases mem_union.mp step.1 with lo|hi
        · rw [same _ _ lo]; exact ih
        exact (link (mem_union_left _ hi)).trans ih
    have bound : H.edgeSet.ncard ≤ G.edgeSet.ncard := by
      apply rank_of_paths ac
      intro u v h
      rcases inside _ _ h with adj|⟨a,b,mem,rfl,rfl⟩
      · have hit := forest.mem_edgeSet.mpr adj
        rw [labels] at hit
        obtain ⟨a,ha,e⟩ := mem_image.mp hit
        have path : G.Reachable (point (p a)) (point (q a)) := by
          rcases cover a ha with direct|⟨b,hb,eq,r⟩
          · exact travel direct
          rw [eq]
          refine (travel r).trans ?_
          by_cases same : point (p b) = point (q b)
          · rw [same]
          exact Adj.reachable ⟨mem_union_left _ (mem_image_of_mem label hb),same⟩
        rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact path
        exact path.symm
      exact link (by by_cases h : s(a,b) ∈ B
                     · exact mem_union_left _ h
                     exact mem_union_right _ (mem_sdiff.mpr ⟨mem,h⟩))
    rw [count,labels,Set.ncard_coe_finset,card_image_iff.mpr unique] at bound
    have incl : G.edgeSet ⊆ ↑Z := by
      unfold G
      rw [edgeSet_fromEdgeSet]
      exact Set.sdiff_subset
    have estimate : F.card + K.card ≤ R.card + E.card := by
      refine bound.trans ((Set.ncard_mono incl).trans ?_)
      rw [Set.ncard_coe_finset]
      exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    have upper : E.card ≤ B.card + (K \ B).card := card_union_le _ _
    have split := card_sdiff_add_card_inter K B
    omega
  intro a b mem P lo fixed later
  let Q := fun w => ∃ x, point x = w ∧ P x
  have eq (x) : Q (point x) ↔ P x := by
    refine ⟨fun ⟨y,e,h⟩ => ?_,fun h => ⟨x,rfl,h⟩⟩
    exact (propagate (closed _ _ e) P (fun _ _ f => lo _ _ f.1)).mp h
  rw [←eq a,←eq b]
  refine span a b mem Q ?_ ?_
  · intro u v h
    have hit := forest.mem_edgeSet.mpr h
    rw [labels] at hit
    obtain ⟨i,hi,e⟩ := mem_image.mp hit
    have r := (eq (p i)).trans ((fixed i hi).trans (eq (q i)).symm)
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact r
    exact r.symm
  intro x y hx le
  exact (eq x).trans ((later _ _ hx le).trans (eq y).symm)

end Reservations.Spokes
#print axioms Reservations.Spokes.ordered_refund
