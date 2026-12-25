import Reservations.PairBridge

/-!
# Restoring the removed vertices of a merger

The indices of the surviving graph embed in the original child set.
Images of forests under this inclusion are acyclic, including when the
complement contains isolated vertices. We use the image of the original
labels, so no new parallel edges are introduced.
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
set_option maxHeartbeats 1800000

section Inclusion
variable {k m : ℕ} {A : Labels k} {g : Fin k → Fin m} {i j : Fin k}

/-- Pull a single image adjacency back to an original adjacency. -/
theorem lift_image_adj {a b : Fin m}
    (he : (edgeGraph (A.image (Sym2.map g))).Adj a b) :
    ∃ u v, g u = a ∧ g v = b ∧ (edgeGraph A).Adj u v := by
  obtain ⟨h,hn⟩ := edgeGraph_adj.mp he
  obtain ⟨e,hA,eq⟩ := mem_image.mp h
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.map_mk] at eq
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨u,v,rfl,rfl,edgeGraph_adj.mpr ⟨hA,fun h => hn (congrArg g h)⟩⟩
    · exact ⟨v,u,rfl,rfl,(edgeGraph_adj.mpr ⟨hA,fun h => hn (congrArg g h.symm)⟩).symm⟩

theorem image_reach (hg : Function.Injective g)
    (h : (edgeGraph A).Reachable i j) :
    (edgeGraph (A.image (Sym2.map g))).Reachable (g i) (g j) := by
  refine propagate_reachable h
    (fun v => (edgeGraph (A.image (Sym2.map g))).Reachable (g i) (g v)) (.refl _) ?_
  intro u v hu huv
  obtain ⟨he,hn⟩ := edgeGraph_adj.mp huv
  exact hu.trans (edgeGraph_adj.mpr ⟨mem_image_of_mem (Sym2.map g) he,hg.ne hn⟩).reachable

theorem image_acyclic (hg : Function.Injective g) (ha : (edgeGraph A).IsAcyclic) :
    (edgeGraph (A.image (Sym2.map g))).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro a b hab
  obtain ⟨i,j,rfl,rfl,hij⟩ := lift_image_adj hab
  apply isBridge_iff.mpr
  intro h
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ha hij)
  let M := (edgeGraph A).deleteEdges {s(i,j)}
  refine propagate_reachable h (fun v => ∀ u, g u = v → M.Reachable i u)
    (fun u hu => by rw [hg hu]) ?_ j rfl
  intro a b ha' h' v hv
  obtain ⟨he,hd⟩ := deleteEdges_adj.mp h'
  obtain ⟨u,w,hu,hw,hew⟩ := lift_image_adj he
  have : w = v := hg (hw.trans hv.symm)
  subst w
  refine (ha' u hu).trans (show M.Adj u v from deleteEdges_adj.mpr ⟨hew,?_⟩).reachable
  intro hf
  apply hd
  rw [Set.mem_singleton_iff,← hu,← hv]
  exact congrArg (Sym2.map g) (Set.mem_singleton_iff.mp hf)

/-- In a forest extension, a new edge cannot join two vertices that
were already connected in the prescribed subforest. -/
theorem old_edge_of_reach {T : Labels k} (ht : (edgeGraph T).IsAcyclic)
    (hs : A ⊆ T) (he : (edgeGraph T).Adj i j) (hr : (edgeGraph A).Reachable i j) :
    s(i,j) ∈ A := by
  by_contra h
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht he)
  refine hr.mono ?_
  intro u v huv
  exact deleteEdges_adj.mpr ⟨edgeGraph_mono hs huv,
    fun h' => h ((Set.mem_singleton_iff.mp h') ▸ (edgeGraph_adj.mp huv).1)⟩

end Inclusion

namespace Region
variable {n : ℕ} {c x : Vec n} {d : Bands c x} (R : Region d)

def childAt (i : Fin R.children.card) : Piece n := (R.children.equivFin.symm i).val

theorem childAt_mem (i) : R.childAt i ∈ R.children :=
  (R.children.equivFin.symm i).property

theorem childAt_inj : Function.Injective R.childAt :=
  fun _ _ h => R.children.equivFin.symm.injective (Subtype.ext h)

theorem childAt_onto {V : Piece n} (hv : V ∈ R.children) : ∃ i, R.childAt i = V := by
  obtain ⟨i,hi⟩ := R.children.equivFin.symm.surjective ⟨V,hv⟩
  exact ⟨i,congrArg Subtype.val hi⟩

def fullEdges : Labels R.children.card :=
  univ.filter (Sym2.lift ⟨fun i j => R.graph.Adj (R.childAt i) (R.childAt j),
    fun _ _ => propext ⟨Adj.symm, Adj.symm⟩⟩)

theorem mem_fullEdges {i j : Fin R.children.card} :
    s(i,j) ∈ R.fullEdges ↔ R.graph.Adj (R.childAt i) (R.childAt j) := by
  rw [fullEdges,mem_filter,and_iff_right (mem_univ _)]
  rfl

theorem fullEdges_sub : R.fullEdges ⊆ TSPGap.edgeFinset R.children.card := by
  intro e he
  induction e using Sym2.ind with
  | _ i j =>
    have h : i ≠ j := fun h => (R.mem_fullEdges.mp he).ne (congrArg R.childAt h)
    simpa [TSPGap.edgeFinset] using h

theorem fullEdges_adj {i j : Fin R.children.card} :
    (edgeGraph R.fullEdges).Adj i j ↔ R.graph.Adj (R.childAt i) (R.childAt j) := by
  rw [edgeGraph_adj,R.mem_fullEdges]
  exact and_iff_left_of_imp fun h e => h.ne (congrArg R.childAt e)

theorem fullEdges_reach (i j) : (edgeGraph R.fullEdges).Reachable i j := by
  have h := R.graph_connected _ (R.childAt_mem i) _ (R.childAt_mem j)
  refine propagate_reachable h
    (fun V => ∀ k, R.childAt k = V → (edgeGraph R.fullEdges).Reachable i k)
    (fun k hk => by rw [R.childAt_inj hk]) ?_ j rfl
  intro V W hV hw k hk
  obtain ⟨l,hl⟩ := R.childAt_onto hw.2.1
  exact (hV _ hl).trans (R.fullEdges_adj.mpr (by rw [hl,hk]; exact hw.1)).reachable

namespace Schedule
variable {R} (q : Schedule R R.children)

def reinsert (i : Fin q.final.card) : Fin R.children.card :=
  R.children.equivFin ⟨q.U i,q.final_sub (q.U_mem i)⟩

@[simp] theorem reinsert_eq (i) : R.childAt (q.reinsert i) = q.U i := by
  simp only [childAt,reinsert,Equiv.symm_apply_apply]

theorem reinsert_inj : Function.Injective q.reinsert :=
  fun i j h => q.U_inj (by rw [← q.reinsert_eq i,← q.reinsert_eq j,h])

def liftEdges (A : Labels q.final.card) : Labels R.children.card :=
  A.image (Sym2.map q.reinsert)

theorem lift_card (A) : (q.liftEdges A).card = A.card :=
  card_image_of_injective A (Sym2.map.injective q.reinsert_inj)

theorem lift_sub {A} (ha : A ⊆ q.F) : q.liftEdges A ⊆ R.fullEdges := by
  intro e he
  obtain ⟨e,h,rfl⟩ := mem_image.mp he
  induction e using Sym2.ind with
  | _ i j =>
    rw [Sym2.map_mk,R.mem_fullEdges,q.reinsert_eq,q.reinsert_eq]
    exact q.mem_F.mp (ha h)

theorem lift_acyclic {A} (h : (edgeGraph A).IsAcyclic) : (edgeGraph (q.liftEdges A)).IsAcyclic :=
  image_acyclic q.reinsert_inj h

end Schedule
end Region
end Reservations.Bands
