import CloudBlockOffer
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Assemble exactly the block packets selected from the rational
price lists. Their label copies and repair tests are concatenated. -/
namespace Reservations.Paper.Basis.Retail
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule Route SimpleGraph Paths.Graphic Paths.Search Paper.Cable
set_option maxHeartbeats 4500000
set_option maxRecDepth 8900

abbrev Display := Quote × List Quote × List Quote
def select (w : Display) := (buy (w.1 :: (w.2.1 ++ w.2.2))).1
def bundle (xs : List Slip) : Slip := (xs.flatMap Prod.fst,xs.flatMap Prod.snd)
def finish (xs : List Display) : Slip := bundle (xs.map select)

noncomputable section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {J : Finset (Piece n)} {B : q.BlockTrees} {S : q.PriceSeed}
    {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}

theorem bundle_spec {ι : Type} [DecidableEq ι] (k : ι → Kit n) (w : ι → Slip)
    (xs : List ι) (nd : xs.Nodup) (h : ∀ i ∈ xs.toFinset, Codes (k i) (w i)) :
    Codes (∑ i ∈ xs.toFinset, k i) (bundle (xs.map w)) := by
  induction xs with
  | nil => simpa [bundle] using (Codes.empty (n:=n))
  | cons a xs ih =>
    obtain ⟨ha,nd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons] at h ⊢
    rw [sum_insert (by simpa using ha)]
    exact (h a (mem_insert_self _ _)).join (ih nd (fun i hi => h i (mem_insert_of_mem hi)))

def Presented (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)
    (z : Finset (Piece n) → ℝ) (xs : List Display) : Prop :=
  ∃ (l : List (Finset (Piece n))) (w : Finset (Piece n) → Display),
    l.Nodup ∧ l.toFinset = q.blocks.blocks ∧ xs = l.map w ∧
    ∀ J ∈ q.blocks.blocks, Window P A G J (z J) (w J).1 (w J).2.1 (w J).2.2

end
end Reservations.Paper.Basis.Retail

noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search
open Reservations.Paper.Basis Reservations.Paper.Basis.Retail
set_option maxHeartbeats 4600000
set_option maxRecDepth 9800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem presented_bids (z : Finset (Piece n) → ℝ) {xs : List Display}
    (rows : Presented P A G z xs) [Nonempty (Label n)] :
    ∃ a : P.Answer A G, (∑ J ∈ q.blocks.blocks, R.price*P.improved A G J) ≤ a.gain ∧
      R.price*(∑ J ∈ q.blocks.blocks, P.bestOffer A G J) +
        R.price*(Column.B:ℝ)*A.endCharge G (copies a.edges a.index) +
        (∑ J ∈ q.blocks.blocks, P.extraBid A G J (z J)) ≤ a.gain ∧
      Codes a.kit (finish xs) := by
  obtain ⟨l₀,w,nd,eq,rfl,ok⟩ := rows
  choose D code hd using fun J (hj : J ∈ q.blocks.blocks) => (ok J hj).win
  let k := fun J => if h : J ∈ q.blocks.blocks then (D J h).kit else 0
  let E := fun J => if h : J ∈ q.blocks.blocks then (D J h).keep else 0
  let H := fun J => if h : J ∈ q.blocks.blocks then (D J h).free else ∅
  let l := fun J => if h : J ∈ q.blocks.blocks then (D J h).index else P.labels
  have hv : ∀ J ∈ q.blocks.blocks, q.BlockKit J G (k J) :=
    fun J h => by simpa only [k,dite_eq_left h] using (D J h).valid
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
  let keep := ∑ J ∈ q.blocks.blocks, E J
  have split : (∑ J ∈ q.blocks.blocks, k J).1 = keep + copies (q.blocks.blocks.biUnion H) index := by
    rw [Prod.fst_sum,he,← sum_add_distrib]
    refine sum_congr rfl fun J hj => ?_
    simp only [H,k,l,E,dite_eq_left hj]
    exact (D J hj).split
  refine ⟨⟨_,q.assemble_blocks hv,keep,_,index,sub,q.glue_acyclic H hs hf,split,hb,
    fun _ hu => A.count_covered G H hs ha index hb hu,s,h₁,h₂⟩,?_⟩

  have printed : Codes (∑ J ∈ q.blocks.blocks, k J) (finish (l₀.map w)) := by
    rw [finish,List.map_map,←eq]
    apply bundle_spec k (select ∘ w) l₀ nd
    rw [eq]
    intro J hj
    simp only [k,dite_eq_left hj]
    exact code J hj
  let charge := fun b => R.price * S.tracking b
  have add : ∀ D : Finset (Finset (Piece n)),
      cost charge (∑ J ∈ D, E J) =
        ∑ J ∈ D, cost charge (E J) := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp [cost]
    | @insert J D hj ih => rw [sum_insert hj,sum_insert hj,cost_add,ih]
  have earn : (∑ J ∈ q.blocks.blocks,
      (P.credit J (k J) + (∑ i ∈ q.portion P.tree J, P.surchargeAt i) -
        cost charge (E J))) ≤
      P.paid - Charge c c x (∑ J ∈ q.blocks.blocks, k J) - cost charge keep := by
    unfold keep
    simp only [credit,sum_sub_distrib,sum_add_distrib]
    rw [P.paid_exact,map_sum,add]
    exact le_of_eq (by ring)
  constructor
  · refine le_trans (sum_le_sum fun J hj => ?_) earn
    simpa only [k,E,charge,dite_eq_left hj,Alternative.earned] using (hd J hj).1
  refine ⟨?_,printed⟩
  change R.price*(∑ J ∈ q.blocks.blocks, P.bestOffer A G J) +
    R.price*(Column.B:ℝ)*A.endCharge G (copies (q.blocks.blocks.biUnion H) index) +
      (∑ J ∈ q.blocks.blocks, P.extraBid A G J (z J)) ≤ _
  rw [he,map_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine le_trans (sum_le_sum fun J hj => ?_) earn
  simpa only [k,H,l,E,charge,dite_eq_left hj,Alternative.earned,Alternative.ends] using (hd J hj).2

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.presented_bids
