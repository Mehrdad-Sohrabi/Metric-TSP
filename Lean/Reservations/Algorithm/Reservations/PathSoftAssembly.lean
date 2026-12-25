import Reservations.PathSoftOffer

/-! # Assembling the actual reservations and counting all bypass ends -/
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

theorem assemble_soft (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full) (ha' : A.AllShares)
    [Nonempty (Label n)] :
    ∃ a : P.Answer A G, (∑ J ∈ q.blocks.blocks, R.price*P.improved A G J) ≤ a.gain ∧
      R.price*(∑ J ∈ q.blocks.blocks, P.bestOffer A G J) +
        R.price*(Column.B:ℝ)*A.endCharge G (copies a.edges a.index) ≤ a.gain := by
  choose D hd using fun J (hj : J ∈ q.blocks.blocks) => P.respond_soft A G hc hx hq ha' hj
  let k := fun J => if h : J ∈ q.blocks.blocks then (D J h).kit else 0
  let E := fun J => if h : J ∈ q.blocks.blocks then (D J h).pay else ∅
  let H := fun J => if h : J ∈ q.blocks.blocks then (D J h).free else ∅
  let l := fun J => if h : J ∈ q.blocks.blocks then (D J h).index else P.labels
  have hv : ∀ J ∈ q.blocks.blocks, q.BlockKit J G (k J) :=
    fun J h => by simpa only [k,dite_eq_left h] using (D J h).valid
  have hp : ∀ J ∈ q.blocks.blocks, E J ⊆ q.portion P.tree J \ P.stopped :=
    fun J h => by simpa only [E,dite_eq_left h] using (D J h).charged
  have hs : ∀ J ∈ q.blocks.blocks, H J ⊆ q.blockEdges J :=
    fun J h => by simpa only [H,dite_eq_left h] using (D J h).sub
  have hf : ∀ J ∈ q.blocks.blocks, (edgeGraph (H J)).IsAcyclic :=
    fun J h => by simpa only [H,dite_eq_left h] using (D J h).forest
  have ha : ∀ J ∈ q.blocks.blocks, (J ∩ A.edits G).Nonempty → (H J).Nonempty :=
    fun J h => by simpa only [H,dite_eq_left h] using (D J h).active
  have hdj : (↑q.blocks.blocks : Set _).PairwiseDisjoint H :=
    fun _ hj _ hk hn => (q.disjoint_blocks hj hk hn).mono (hs _ hj) (hs _ hk)
  obtain ⟨index,hi,he⟩ := label_union _ H hdj l
  have hb : ∀ e ∈ q.blocks.blocks.biUnion H, index e ∈ Paths.Search.labels q.U e := by
    intro e hm
    obtain ⟨J,hj,hh⟩ := mem_biUnion.mp hm
    rw [hi _ hj _ hh]
    simp only [H,l,dite_eq_left hj] at hh ⊢
    exact (D J hj).belongs _ hh
  obtain ⟨s,h₁,h₂⟩ := A.count_extra G H P.stopped
    (fun J h => by simpa only [H,dite_eq_left h] using (D J h).change)
    (fun J h => by simpa only [H,dite_eq_left h] using (D J h).single)
  have sub : q.blocks.blocks.biUnion H ⊆ q.F := by
    intro e hm
    obtain ⟨J,hj,hh⟩ := mem_biUnion.mp hm
    exact q.block_sub J (hs _ hj hh)
  let keep := ∑ J ∈ q.blocks.blocks, copies (E J) P.labels
  have split : (∑ J ∈ q.blocks.blocks, k J).1 = keep + copies (q.blocks.blocks.biUnion H) index := by
    rw [Prod.fst_sum,he,← sum_add_distrib]
    refine sum_congr rfl fun J hj => ?_
    simp only [H,k,l,E,dite_eq_left hj]
    exact (D J hj).split
  refine ⟨⟨_,q.assemble_blocks hv,keep,_,index,sub,q.glue_acyclic H hs hf,split,hb,
    fun _ hu => A.count_covered G H hs ha index hb hu,s,h₁,h₂⟩,?_⟩
  let charge := fun b => R.price * S.tracking b
  have add : ∀ D : Finset (Finset (Piece n)),
      cost charge (∑ J ∈ D, copies (E J) P.labels) =
        ∑ J ∈ D, cost charge (copies (E J) P.labels) := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp [cost]
    | @insert J D hj ih => rw [sum_insert hj,sum_insert hj,cost_add,ih]
  have earn : (∑ J ∈ q.blocks.blocks,
      (P.credit J (k J) + (∑ i ∈ q.portion P.tree J, P.surchargeAt i) -
        cost charge (copies (E J) P.labels))) ≤
      P.paid - Charge c c x (∑ J ∈ q.blocks.blocks, k J) - cost charge keep := by
    unfold keep
    simp only [credit,sum_sub_distrib,sum_add_distrib]
    rw [P.paid_exact,map_sum,add]
    exact le_of_eq (by ring)
  constructor
  · refine le_trans (sum_le_sum fun J hj => ?_) earn
    simpa only [k,E,charge,dite_eq_left hj,Decision.earned] using (hd J hj).1
  change R.price*(∑ J ∈ q.blocks.blocks, P.bestOffer A G J) +
    R.price*(Column.B:ℝ)*A.endCharge G (copies (q.blocks.blocks.biUnion H) index) ≤ _
  rw [he,map_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine le_trans (sum_le_sum fun J hj => ?_) earn
  simpa only [k,H,l,E,charge,dite_eq_left hj,Decision.earned,Decision.ends] using (hd J hj).2

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.assemble_soft
