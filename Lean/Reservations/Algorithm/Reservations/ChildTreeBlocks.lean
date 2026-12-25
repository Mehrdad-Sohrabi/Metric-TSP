import Reservations.ChildTree

/-!
# Extending the surviving block forest to a full children tree

Step 2 of the §6 plan in `Notes/Paths.md`.

The final shores of a schedule are children of the region, so their indices
embed into the child indices (`Schedule.emb`). The surviving block forest
`B.all` maps through this embedding to an acyclic set of full labels
(`BlockTrees.lift_acyclic`), which extends to a spanning forest of the
children graph (`BlockTrees.full_tree`). The extension adds exactly
`q.attachmentCount` edges, and each added edge has an endpoint outside the
final shores: two surviving endpoints are already joined by the forest.
-/

noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical SimpleGraph

/-- Reachability pulls back along an injective relabelling whose image graph
only joins images of joined vertices. -/
theorem reach_pull {k m : ℕ} {f : Fin k → Fin m} (hf : Function.Injective f)
    {G : SimpleGraph (Fin k)} {H : SimpleGraph (Fin m)}
    (hadj : ∀ u v, H.Adj u v → ∃ a b, f a = u ∧ f b = v ∧ G.Adj a b) {a b : Fin k}
    (h : H.Reachable (f a) (f b)) : G.Reachable a b := by
  refine propagate_reachable h (fun v => ∀ b, f b = v → G.Reachable a b)
    (fun b hb => by rw [hf hb]) ?_ b rfl
  intro u v hu huv b' hb'
  obtain ⟨a1,b1,h1,h2,hg⟩ := hadj u v huv
  have hb : b1 = b' := hf (h2.trans hb'.symm)
  subst hb
  exact (hu a1 h1).trans hg.reachable

/-- Relabelling label sets along an injective map of indices. -/
def relabel {k m : ℕ} (f : Fin k → Fin m) (A : Finset (Sym2 (Fin k))) :
    Finset (Sym2 (Fin m)) := A.image (Sym2.map f)

theorem mem_relabel {k m : ℕ} {f : Fin k → Fin m} {A : Finset (Sym2 (Fin k))}
    {e : Sym2 (Fin m)} : e ∈ relabel f A ↔ ∃ e' ∈ A, Sym2.map f e' = e := mem_image

theorem relabel_card {k m : ℕ} {f : Fin k → Fin m} (hf : Function.Injective f)
    (A : Finset (Sym2 (Fin k))) : (relabel f A).card = A.card :=
  card_image_of_injective _ (Sym2.map.injective hf)

theorem relabel_mono {k m : ℕ} {f : Fin k → Fin m} {A B : Finset (Sym2 (Fin k))}
    (h : A ⊆ B) : relabel f A ⊆ relabel f B := image_subset_image h

/-- An adjacency of the relabelled graph comes from an adjacency of the original. -/
theorem relabel_adj {k m : ℕ} {f : Fin k → Fin m} {A : Finset (Sym2 (Fin k))} {u v : Fin m}
    (h : (edgeGraph (relabel f A)).Adj u v) :
    ∃ a b, f a = u ∧ f b = v ∧ s(a,b) ∈ A := by
  obtain ⟨hm,-⟩ := edgeGraph_adj.mp h
  obtain ⟨e,he,hev⟩ := mem_relabel.mp hm
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.map_mk, Sym2.eq_iff] at hev
    rcases hev with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact ⟨a,b,h1,h2,he⟩
    · exact ⟨b,a,h2,h1,Sym2.eq_swap ▸ he⟩

/-- Relabelling along an injective map keeps a label set acyclic. -/
theorem relabel_acyclic {k m : ℕ} {f : Fin k → Fin m} (hf : Function.Injective f)
    {A : Finset (Sym2 (Fin k))} (hA : (edgeGraph A).IsAcyclic) :
    (edgeGraph (relabel f A)).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro v w hvw
  obtain ⟨a,b,rfl,rfl,hab⟩ := relabel_adj hvw
  have hne : a ≠ b := fun h => (edgeGraph_adj.mp hvw).2 (congrArg f h)
  have hbr := isAcyclic_iff_forall_adj_isBridge.mp hA (edgeGraph_adj.mpr ⟨hab,hne⟩)
  rw [isBridge_iff] at hbr ⊢
  intro hreach
  refine hbr (reach_pull hf ?_ hreach)
  intro u v' huv
  rw [deleteEdges_adj] at huv
  obtain ⟨a1,b1,h1,h2,hm⟩ := relabel_adj huv.1
  refine ⟨a1,b1,h1,h2,?_⟩
  rw [deleteEdges_adj]
  refine ⟨edgeGraph_adj.mpr ⟨hm,fun h => (edgeGraph_adj.mp huv.1).2 ?_⟩,fun hs => huv.2 ?_⟩
  · rw [← h1, ← h2, h]
  · rw [Set.mem_singleton_iff] at hs ⊢
    rw [← h1, ← h2, ← Sym2.map_mk, hs, Sym2.map_mk]

/-- Reachability pushes forward along a relabelling. -/
theorem relabel_reach {k m : ℕ} {f : Fin k → Fin m} (hf : Function.Injective f)
    {A : Finset (Sym2 (Fin k))} {a b : Fin k} (h : (edgeGraph A).Reachable a b) :
    (edgeGraph (relabel f A)).Reachable (f a) (f b) := by
  let φ : edgeGraph A →g edgeGraph (relabel f A) :=
    ⟨f, fun {u v} huv => by
      obtain ⟨hm,hne⟩ := edgeGraph_adj.mp huv
      exact edgeGraph_adj.mpr ⟨mem_relabel.mpr ⟨_,hm,Sym2.map_mk f u v⟩,
        fun h => hne (hf h)⟩⟩
  exact h.map φ

namespace Region.Schedule
open Residual Paths.Graphic RecursiveTSP

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children)

/-- The child index of a final shore. -/
def emb (i : Fin q.final.card) : Fin R.children.card :=
  R.kids.symm ⟨q.U i, q.final_sub (q.U_mem i)⟩

theorem kid_emb (i : Fin q.final.card) : R.kid (q.emb i) = q.U i := by
  simp [emb, Region.kid]

theorem emb_inj : Function.Injective q.emb := fun i j h => q.U_inj (by
  rw [← q.kid_emb i, ← q.kid_emb j, h])

theorem relabel_F_sub : relabel q.emb q.F ⊆ R.full := by
  intro e he
  obtain ⟨e',he',rfl⟩ := mem_relabel.mp he
  induction e' using Sym2.ind with
  | _ i j =>
    rw [Sym2.map_mk, Region.mem_full, q.kid_emb, q.kid_emb]
    exact q.mem_F.mp he'

theorem count_attach_of_forest {T : Labels q.final.card} (hT : Forest T q.F) :
    (T.card : ℝ) + q.attachmentCount = (R.children.card : ℝ) - 1 := by
  have hh := q.decompose (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  have hr := congrArg (Nat.cast : ℕ → ℝ)
    (card_add_numComp_of_isAcyclic (hT.sub.trans q.F_sub) hT.acyclic)
  rw [numComp_eq_of_reachable_eq hT.reach,Nat.cast_add,← q.pieces_card,q.piece_count] at hr
  unfold attachmentCount
  linarith only [hh,hr]

namespace BlockTrees
variable {q} (B : BlockTrees q)

/-- The surviving block forest on child indices. -/
def lift : Labels R.children.card := relabel q.emb B.all

theorem lift_sub : B.lift ⊆ R.full := (relabel_mono B.sub).trans q.relabel_F_sub

theorem lift_acyclic : (edgeGraph B.lift).IsAcyclic := relabel_acyclic q.emb_inj B.forest.acyclic

theorem lift_card : B.lift.card = B.all.card := relabel_card q.emb_inj _

/-- The surviving block forest extends to a spanning forest of the children
graph. The extension adds `q.attachmentCount` edges, none of which joins two
final shores. -/
theorem full_tree : ∃ T : Labels R.children.card, Forest T R.full ∧ B.lift ⊆ T ∧
    ((T \ B.lift).card : ℝ) = q.attachmentCount ∧
    ∀ i j, s(q.emb i, q.emb j) ∈ T \ B.lift → False := by
  obtain ⟨T,hT,hsub⟩ := R.exists_tree B.lift_sub B.lift_acyclic
  refine ⟨T,hT,hsub,?_,?_⟩
  · have h1 := R.tree_card hT
    have h2 := q.count_attach_of_forest B.forest
    have h3 : ((T \ B.lift).card : ℝ) = T.card - B.lift.card := by
      rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    rw [h3, B.lift_card]
    have h1' : (T.card : ℝ) + 1 = R.children.card := by exact_mod_cast h1
    linarith only [h1',h2]
  · intro i j hij
    obtain ⟨hT',hnot⟩ := mem_sdiff.mp hij
    have hne : q.emb i ≠ q.emb j := by
      intro h
      have := R.full_sub (hT.sub hT')
      rw [h] at this
      simp [TSPGap.edgeFinset] at this
    have hij' : s(i,j) ∈ q.F := by
      have := hT.sub hT'
      rw [Region.mem_full, q.kid_emb, q.kid_emb] at this
      exact q.mem_F.mpr this
    have hreach : (edgeGraph B.all).Reachable i j := by
      rw [B.reach]
      exact (edgeGraph_adj.mpr ⟨hij',fun h => hne (congrArg q.emb h)⟩).reachable
    have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT.acyclic
      (edgeGraph_adj.mpr ⟨hT',hne⟩)
    rw [isBridge_iff] at hbr
    apply hbr
    refine (relabel_reach q.emb_inj hreach).mono ?_
    intro u v huv
    rw [deleteEdges_adj]
    obtain ⟨hm,hne'⟩ := edgeGraph_adj.mp huv
    refine ⟨edgeGraph_adj.mpr ⟨hsub hm,hne'⟩,?_⟩
    rw [Set.mem_singleton_iff]
    intro h
    exact hnot (h ▸ hm)

end BlockTrees
end Region.Schedule
end Reservations.Bands
