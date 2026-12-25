import Reservations.PathIndexed

/-!
# Converting component counts into the graphic ranks of a block
Outside the block every unused child contributes one zero-rank class.
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
set_option maxHeartbeats 1800000

namespace Residual
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {J A : Finset V}

theorem local_card (h : J ⊆ A) (hs : ∀ a b, G.Adj a b → a ∈ J ∧ b ∈ J) :
    (clusters G A).card = (clusters G J).card + (A \ J).card := by
  let U := A \ J
  have ho : SimpleOutside G A U :=
    outside_independent fun u hu v _ he => (mem_sdiff.mp hu).2 (hs u v he).1
  have hr : Exposure.remaining G A = Exposure.remaining G J := by
    ext a b
    exact ⟨fun he => ⟨he.1,hs _ _ he.1⟩,fun he => ⟨he.1,h he.2.1,h he.2.2⟩⟩
  have he (u) (hu : u ∈ J) : cluster G A u = cluster G J u := by
    ext v
    rw [mem_cluster,mem_cluster,hr]
    refine ⟨fun hv => ⟨?_,hv.2⟩,fun hv => ⟨h hv.1,hv.2⟩⟩
    exact propagate_reachable hv.2 (fun w => w ∈ J) hu (fun _ _ _ hw => hw.2.2)
  have h₁ : selected G A U = clusters G J := by
    rw [selected_image,show A \ U = J by
      ext b
      simp only [U,mem_sdiff]
      exact ⟨fun hh => by_contra (fun hn => hh.2 ⟨hh.1,hn⟩),fun hh => ⟨h hh,fun hn => hn.2 hh⟩⟩]
    exact image_congr he
  have h₂ : unabsorbed G A U = U := by
    apply filter_true_of_mem
    intro u hu v hv
    obtain ⟨hv,hr'⟩ := mem_cluster.mp hv
    have hn : v ∉ J := propagate_reachable hr' (fun w => w ∉ J)
      (mem_sdiff.mp hu).2 (fun _ _ h he => False.elim (h (hs _ _ he.1).1))
    exact mem_sdiff.mpr ⟨hv,hn⟩
  rw [selected_card (show U ⊆ A from sdiff_subset) ho,h₁,h₂]

end Residual

namespace Region.Schedule
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {B H : Labels q.final.card} {J : Finset (Piece n)}

theorem local_numComp (hj : J ⊆ q.final) (hb : B ⊆ q.blockEdges J) :
    numComp B = (clusters (q.indexed B) J).card + (q.final \ J).card := by
  rw [← q.indexed_card,local_card hj (fun _ _ he => q.indexed_local hb he)]

theorem local_rank (hj : J ⊆ q.final) (hh : H ⊆ q.blockEdges J) (hb : B ⊆ q.blockEdges J) :
    Paths.Graphic.rank H B =
      (componentRank (q.indexed H) (q.indexed (H ∪ B)) J:ℝ) := by
  rw [Paths.Graphic.rank,componentRank,q.local_numComp hj hh,q.local_numComp hj (union_subset hh hb)]
  push_cast
  ring

end Region.Schedule
end Reservations.Bands
