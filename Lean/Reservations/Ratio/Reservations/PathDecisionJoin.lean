import Reservations.PathDecision
import Reservations.PathDecisionRank
import Reservations.PathTariffPaid

/-!
# Section 6.3, combining valid block choices at their true cost

Each answer pays the charged surviving original labels, and retains
a concrete acyclic set of the other labels, one extra per edited
component at most. The price lower bound aggregates without dropping
any reserved rules.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

structure Answer where
  kit : Kit n
  final : q.FinalKit G kit
  keep : Edges n
  edges : Labels q.final.card
  index : Label q.final.card → Label n
  sub : edges ⊆ q.F
  acyclic : (edgeGraph edges).IsAcyclic
  split : kit.1 = keep + copies edges index
  belongs : ∀ e ∈ edges, index e ∈ Paths.Search.labels q.U e
  covered : ∀ U ∈ A.blockedSites G, ∃ V ∈ cluster R.graph q.final U,
    0 < crossings V (copies edges index)
  source : Label q.final.card → Finset (Piece n)
  fromEdit : ∀ e ∈ edges \ P.stopped, source e ∈ A.touched G
  once : Set.InjOn source ↑(edges \ P.stopped)

def Answer.gain {P : PriceRun S B} {A : RegionalDirections B P.tree} {G}
    (a : P.Answer A G) := P.paid - Charge c c x a.kit -
      cost (fun b => R.price * S.tracking b) a.keep

theorem assemble (w : Finset (Piece n) → ℝ) [Nonempty (Label n)]
    (choices : ∀ J ∈ q.blocks.blocks, ∃ D : P.Decision A G J, w J ≤ P.credit J D.kit) :
    ∃ a : P.Answer A G, (∑ J ∈ q.blocks.blocks, w J) ≤ a.gain := by
  choose D hd using choices
  let k := fun J => if h : J ∈ q.blocks.blocks then (D J h).kit else 0
  let E := fun J => if h : J ∈ q.blocks.blocks then (D J h).pay else ∅
  let H := fun J => if h : J ∈ q.blocks.blocks then (D J h).free else ∅
  let l := fun J => if h : J ∈ q.blocks.blocks then (D J h).index else P.labels
  have hv : ∀ J ∈ q.blocks.blocks, q.BlockKit J G (k J) :=
    fun J h => by simpa only [k,dif_pos h] using (D J h).valid
  have hp : ∀ J ∈ q.blocks.blocks, E J ⊆ q.portion P.tree J \ P.stopped :=
    fun J h => by simpa only [E,dif_pos h] using (D J h).charged
  have hs : ∀ J ∈ q.blocks.blocks, H J ⊆ q.blockEdges J :=
    fun J h => by simpa only [H,dif_pos h] using (D J h).sub
  have hf : ∀ J ∈ q.blocks.blocks, (edgeGraph (H J)).IsAcyclic :=
    fun J h => by simpa only [H,dif_pos h] using (D J h).forest
  have ha : ∀ J ∈ q.blocks.blocks, (J ∩ A.edits G).Nonempty → (H J).Nonempty :=
    fun J h => by simpa only [H,dif_pos h] using (D J h).active
  have hdj : (↑q.blocks.blocks : Set _).PairwiseDisjoint H :=
    fun _ hj _ hk hn => (q.disjoint_blocks hj hk hn).mono (hs _ hj) (hs _ hk)
  obtain ⟨index,hi,he⟩ := label_union _ H hdj l
  have hb : ∀ e ∈ q.blocks.blocks.biUnion H, index e ∈ Paths.Search.labels q.U e := by
    intro e hm
    obtain ⟨J,hj,hh⟩ := mem_biUnion.mp hm
    rw [hi _ hj _ hh]
    simp only [H,l,dif_pos hj] at hh ⊢
    exact (D J hj).belongs _ hh
  obtain ⟨s,h₁,h₂⟩ := A.count_extra G H P.stopped
    (fun J h => by simpa only [H,dif_pos h] using (D J h).change)
    (fun J h => by simpa only [H,dif_pos h] using (D J h).single)
  have sub : q.blocks.blocks.biUnion H ⊆ q.F := by
    intro e hm
    obtain ⟨J,hj,hh⟩ := mem_biUnion.mp hm
    exact q.block_sub J (hs _ hj hh)
  let keep := ∑ J ∈ q.blocks.blocks, copies (E J) P.labels
  have split : (∑ J ∈ q.blocks.blocks, k J).1 = keep + copies (q.blocks.blocks.biUnion H) index := by
    rw [Prod.fst_sum,he,← sum_add_distrib]
    refine sum_congr rfl fun J hj => ?_
    simp only [H,k,l,E,dif_pos hj]
    exact (D J hj).split
  refine ⟨⟨_,q.assemble_blocks hv,keep,_,index,sub,q.glue_acyclic H hs hf,split,hb,
    fun _ hu => A.count_covered G H hs ha index hb hu,s,h₁,h₂⟩,?_⟩
  have h : (∑ J ∈ q.blocks.blocks, w J) ≤ ∑ J ∈ q.blocks.blocks, P.credit J (k J) :=
    sum_le_sum fun J hj => by simpa only [k,dif_pos hj] using hd J hj
  change _ ≤ P.paid - Charge c c x (∑ J ∈ q.blocks.blocks, k J) -
    cost (fun b => R.price * S.tracking b) (∑ J ∈ q.blocks.blocks, copies (E J) P.labels)
  simp only [credit,sum_sub_distrib] at h
  rw [P.paid_exact,map_sum]
  linarith only [h,P.retained_total E hp]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.assemble
