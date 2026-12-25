import Reservations.ChildEmbedding
import Reservations.PathBlockTrees
import Reservations.PathSearchBill

/-!
# Completion of the common tree in one region

Extend a given family of block trees, without changing any edge with
two surviving endpoints. The exact attachment count is derived from
the component identity of the removal schedule. We use an arbitrary
extension throughout, so the construction also applies to any specified
attachment tree that preserves the block trees.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Paths.Graphic
set_option maxHeartbeats 2100000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children}

structure Completion (B : BlockTrees q) where
  edges : Labels R.children.card
  full : Forest edges R.fullEdges
  keeps : q.liftEdges B.all ⊆ edges

theorem BlockTrees.complete (B : BlockTrees q) : Nonempty (Completion B) := by
  obtain ⟨A,hA,h⟩ := Paths.Graphic.extend R.fullEdges_sub (q.lift_sub B.sub)
    (q.lift_acyclic B.forest.acyclic)
  exact ⟨⟨A,hA,h⟩⟩

namespace Completion
variable {B : BlockTrees q} (E : Completion B)

def added := E.edges \ q.liftEdges B.all

theorem reach (i j) : (edgeGraph E.edges).Reachable i j := by
  rw [E.full.reach]
  exact R.fullEdges_reach i j

theorem spanning : (edgeGraph E.edges).IsTree := by
  have h := R.two_children
  have : Nonempty (Fin R.children.card) := ⟨⟨0,by omega⟩⟩
  exact ⟨⟨E.reach⟩,E.full.acyclic⟩

theorem size : E.edges.card + 1 = R.children.card := by
  have h := E.spanning.card_edgeFinset
  rw [edgeFinset_edgeGraph (E.full.sub.trans R.fullEdges_sub),Fintype.card_fin] at h
  omega

theorem has_old {i j : Fin q.final.card}
    (he : s(q.reinsert i,q.reinsert j) ∈ E.edges) : s(i,j) ∈ B.all := by
  have h := R.mem_fullEdges.mp (E.full.sub he)
  rw [q.reinsert_eq,q.reinsert_eq] at h
  have hr : (edgeGraph B.all).Reachable i j := by
    rw [B.reach]
    exact (q.F_adj.mpr h).reachable
  have he' : (edgeGraph E.edges).Adj (q.reinsert i) (q.reinsert j) :=
    edgeGraph_adj.mpr ⟨he,q.reinsert_inj.ne (q.F_adj.mpr h).ne⟩
  have hm := old_edge_of_reach E.full.acyclic E.keeps he' (image_reach q.reinsert_inj hr)
  obtain ⟨e,he,eq⟩ := mem_image.mp hm
  have eq' : e = s(i,j) := Sym2.map.injective q.reinsert_inj eq
  exact eq' ▸ he

theorem added_incident {i j : Fin R.children.card} (he : s(i,j) ∈ E.added) :
    R.childAt i ∉ q.final ∨ R.childAt j ∉ q.final := by
  by_contra! h
  obtain ⟨u,hu⟩ := q.U_onto h.1
  obtain ⟨v,hv⟩ := q.U_onto h.2
  have hi := R.childAt_inj ((q.reinsert_eq u).trans hu)
  have hj := R.childAt_inj ((q.reinsert_eq v).trans hv)
  subst i
  subst j
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  exact hn (mem_image_of_mem (Sym2.map q.reinsert) (E.has_old he))

theorem added_count : (E.added.card:ℝ) = q.attachmentCount := by
  have hf : (R.children.card:ℝ) = q.final.card + (q.steps.card:ℝ)*(1+1) := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using q.decompose (fun _ => 1)
  have hs : (E.edges.card:ℝ) + 1 = R.children.card := by exact_mod_cast E.size
  have ht : (B.all.card:ℝ) + q.pieces.card = q.final.card := by
    rw [q.pieces_card]
    exact_mod_cast B.count
  have ha : (E.added.card:ℝ) + B.all.card = E.edges.card := by
    have h := card_sdiff_add_card_eq_card E.keeps
    rw [q.lift_card] at h
    exact_mod_cast h
  unfold attachmentCount
  linarith only [hf,hs,ht,ha,q.piece_count]

/-- Reindex an arbitrary sum over the complete tree by its two sources. -/
theorem sum_split {M : Type*} [AddCommMonoid M] (f : Label R.children.card → M) :
    (∑ e ∈ E.edges, f e) = (∑ e ∈ E.added, f e) +
      ∑ e ∈ B.all, f (Sym2.map q.reinsert e) := by
  unfold added
  rw [← sum_image (s := B.all) (f := f) (Sym2.map.injective q.reinsert_inj).injOn]
  exact (sum_sdiff E.keeps).symm

end Completion
end Reservations.Bands.Region.Schedule
