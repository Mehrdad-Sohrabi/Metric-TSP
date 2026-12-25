import Reservations.PathCarrierBypass
import Reservations.PathForestGlue
import Reservations.PathSelectedEdits

/-!
# Section 6.3, labeled choices before and after a bypass

Every choice records the retained paid labels and the unmarked forest
of completions and bypasses. Only the chosen block of an edited component
can add an unmarked edge. The charge here is on the true reserved kit.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H Y : Labels q.final.card}
  {U p t : Piece n} {l : Label q.final.card → Label n} {G : Edges n}

theorem split_copies (H Y : Labels q.final.card) (l : Label q.final.card → Label n) :
    copies (H \ Y) l + copies (H ∩ Y) l = copies H l := by
  simp only [copies_as_sum]
  rw [add_comm,sum_inter_add_sum_sdiff]

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem atTree (hj : J ∈ q.blocks.blocks) : q.OnTree (q.portion P.tree J) J P.labels :=
  ⟨hj,q.portion_forest ⟨P.search.sub,P.search.forest,P.search.complete⟩ hj,
    fun _ h => P.bought.label _ (mem_inter.mp h).1⟩

structure Decision (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
    (J : Finset (Piece n)) where
  kit : Kit n
  pay : Labels q.final.card
  free : Labels q.final.card
  index : Label q.final.card → Label n
  valid : q.BlockKit J G kit
  split : kit.1 = copies pay P.labels + copies free index
  charged : pay ⊆ q.portion P.tree J \ P.stopped
  sub : free ⊆ q.blockEdges J
  forest : (edgeGraph free).IsAcyclic
  belongs : ∀ e ∈ free, index e ∈ Paths.Search.labels q.U e
  active : (J ∩ A.edits G).Nonempty → free.Nonempty
  change : (free \ P.stopped).Nonempty → (J ∩ A.edits G).Nonempty
  single : (free \ P.stopped).card ≤ 1

def credit (J) (K : Kit n) := (∑ e ∈ q.portion P.tree J, c (P.labels e)) - Charge c c x K

def uneditedChoice (hj : J ∈ q.blocks.blocks) (no : ¬(J ∩ A.edits G).Nonempty)
    {E : Labels q.final.card} (he : E ⊆ q.portion P.tree J)
    {K : Kit n} (hv : q.BlockKit J G K) (hk : K.1 = copies E P.labels) :
    P.Decision A G J where
  kit := K
  pay := E \ P.stopped
  free := E ∩ P.stopped
  index := P.labels
  valid := hv
  split := hk.trans (split_copies E _ _).symm
  charged := sdiff_subset_sdiff he Subset.rfl
  sub := inter_subset_left.trans (he.trans inter_subset_right)
  forest := isAcyclic_of_subset (inter_subset_left.trans he) (P.atTree hj).forest.acyclic
  belongs := fun _ h => (P.atTree hj).label _ (he (mem_inter.mp h).1)
  active := fun h => False.elim (no h)
  change := fun ⟨_,h⟩ => False.elim ((mem_sdiff.mp h).2 (mem_inter.mp (mem_sdiff.mp h).1).2)
  single := card_le_one.mpr fun _ h => False.elim
    ((mem_sdiff.mp h).2 (mem_inter.mp (mem_sdiff.mp h).1).2)

def bypassChoice (hj : J ∈ q.blocks.blocks) (yes : U ∈ J ∩ A.edits G)
    (z : q.Jump (q.portion P.tree J) J U)
    {e : Label q.final.card} (hv : q.BlockKit J G (z.toBypass.kit P.labels e)) :
    P.Decision A G J where
  kit := z.toBypass.kit P.labels e
  pay := q.restEdges (q.portion P.tree J) U \ P.stopped
  free := insert z.idx (q.restEdges (q.portion P.tree J) U ∩ P.stopped)
  index := fun i => if i = z.idx then z.link else P.labels i
  valid := hv
  split := by
    let F := q.restEdges (q.portion P.tree J) U
    let l := fun i => if i = z.idx then z.link else P.labels i
    have hf : z.idx ∉ F := z.fresh (P.atTree hj).sub
    have h' : copies (insert z.idx (F ∩ P.stopped)) l = copies (F ∩ P.stopped) P.labels + {z.link} := by
      rw [copies_as_sum,sum_insert (show z.idx ∉ F ∩ P.stopped from
        fun h => hf (mem_inter.mp h).1),copies_as_sum,add_comm]
      refine congrArg₂ (·+·) (sum_congr rfl fun i hi => ?_) ?_
      · rw [show l i = P.labels i from if_neg (fun he : i = z.idx => hf (he ▸ (mem_inter.mp hi).1))]
      rw [show l z.idx = z.link from if_pos rfl]
    change copies F P.labels + {z.link} = copies (F \ P.stopped) P.labels + _
    rw [h',← add_assoc,split_copies]
  charged := sdiff_subset_sdiff (filter_subset _ _) Subset.rfl
  sub := insert_subset z.block (inter_subset_left.trans ((filter_subset _ _).trans inter_subset_right))
  forest := z.acyclic inter_subset_left (P.atTree hj).forest.acyclic
  belongs := by
    intro i hi
    split
    next he => exact he.symm ▸ z.used
    next he =>
      exact (P.atTree hj).label _ (q.rest_mem.mp (mem_inter.mp
        ((mem_insert.mp hi).resolve_left he)).1).1
  active := fun _ => insert_nonempty _ _
  change := fun _ => ⟨U,yes⟩
  single := card_le_one.mpr fun i hi j hj => by
    have h (b) (hb : b ∈ insert z.idx (q.restEdges (q.portion P.tree J) U ∩ P.stopped) \
        P.stopped) : b = z.idx := (mem_insert.mp (mem_sdiff.mp hb).1).resolve_right
      (fun hm => (mem_sdiff.mp hb).2 (mem_inter.mp hm).2)
    exact (h i hi).trans (h j hj).symm

end PriceRun
end Reservations.Bands.Region.Schedule
