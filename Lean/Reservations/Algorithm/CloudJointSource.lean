import CloudJointMarket
import CloudKeepPortions
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact score and cost data from the rational edge vectors

For each class and either endpoint, visit the unordered pairs of
cities. Record each admissible link with its original price. Compute
the score by subtracting the total mass of nonclass exit edges. -/
namespace Reservations.Paper.Cable.Market
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Assembly.Discount.Cutoff.Quotient
set_option maxHeartbeats 1250000
set_option maxRecDepth 8100

abbrev Survey := Flex.Vectors × Flex.PaidRow
abbrev Supply := Survey × List City

def mask (n : ℕ) (u : City) : Mask := (List.range n).map (u.contains ·)

def outside (p : Flex.PaidRow) (e : Flex.Index) : Bool :=
  hit p.2.1 e && !(Flex.acrossRow p e)

def contribution (v : Flex.Vectors) (p : Flex.PaidRow) (e : Flex.Index) : ℚ :=
  if outside p e then edgeEntry v.1 v.2.2 e.1 e.2 else 0

def measure (v : Flex.Vectors) (p : Flex.PaidRow) : ℚ :=
  1 - ((edgePairs v.1).map (contribution v p)).sum

def passing (v : Flex.Vectors) (p : Flex.PaidRow) (e : Flex.Index) : Bool :=
  Flex.acrossRow p e && decide (edgeEntry v.1 v.2.1 e.1 e.2 < p.1)

def quoteAt (v : Flex.Vectors) (e : Flex.Index) : Quote :=
  (edgeEntry v.1 v.2.1 e.1 e.2,e)

def priceList (v : Flex.Vectors) (p : Flex.PaidRow) : Quotes :=
  ((edgePairs v.1).filter (passing v p)).map (quoteAt v)

def bid (p : Survey) : Offer :=
  (mask p.1.1 p.2.2.1,measure p.1 p.2,priceList p.1 p.2)

def examine (p : Survey) (K : City) : Line :=
  (mask p.1.1 K,bid (p.1,p.2.1,p.2.2.1,K),bid (p.1,p.2.1,p.2.2.2,K))

def catalog (p : Supply) := p.2.map (examine p.1)
def orderFrom (p : Supply) := buy (catalog p)

variable {n : ℕ} {cs xs : List ℚ} {p : Flex.PaidRow} {U K : Piece n} {X : City}

def vector (n : ℕ) (xs : List ℚ) : Label n → ℚ :=
  Sym2.lift ⟨fun i j => edgeEntry n xs i.val j.val,fun i j => edgeEntry_comm ..⟩

theorem vector_cast (e : Label n) : (vector n xs e : ℝ) = edgeVec n xs e := by
  induction e using Sym2.ind with
  | _ i j => rfl

def points (xs : List ℚ) (U K : Piece n) : ℚ :=
  1 - ∑ e ∈ cutEdges U \ betweenEdges U K, vector n xs e

theorem points_cast (xs : List ℚ) (U K : Piece n) :
    (points xs U K:ℝ) = value (edgeVec n xs) U K := by
  simp only [points,value,Rat.cast_sub,Rat.cast_one,Rat.cast_sum,vector_cast]

theorem mask_eq (s : Side U X) : mask n X = Listing.bits U := by
  apply List.ext_getElem
  · simp [mask,Listing.bits]
  intro j hj _
  have lt : j < n := by simpa [mask] using hj
  simp [mask,Listing.bits,lt,s ⟨j,lt⟩]

theorem across_iff (hu : Side U p.2.1) (hk : Side K p.2.2) (u v : Fin n) :
    Flex.acrossRow p (u.val,v.val) = true ↔ s(u,v) ∈ betweenEdges U K := by
  simp only [Flex.acrossRow,Bool.or_eq_true,Bool.and_eq_true,List.contains_iff_mem,
    hu u,hu v,hk u,hk v,mem_betweenEdges_pair]

theorem outside_iff (hu : Side U p.2.1) (hk : Side K p.2.2) (u v : Fin n) :
    outside p (u.val,v.val) = true ↔ s(u,v) ∈ cutEdges U \ betweenEdges U K := by
  simp only [outside,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,
    hit_spec hu u v,across_iff hu hk u v,mem_sdiff]

theorem measure_eq (hu : Side U p.2.1) (hk : Side K p.2.2) :
    measure (n,cs,xs) p = points xs U K := by
  let f := fun e : Label n =>
    if e ∈ cutEdges U \ betweenEdges U K then vector n xs e else 0
  have sub : cutEdges U \ betweenEdges U K ⊆ completeEdges (Fin n) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have ne : u ≠ v := by
        rintro rfl
        have bad := (mem_sdiff.mp he).1
        simp [mem_cutEdges_pair] at bad
      simpa [completeEdges] using ne
  have rep : (∑ e ∈ cutEdges U \ betweenEdges U K, vector n xs e) =
      ∑ e ∈ completeEdges (Fin n), f e := by
    unfold f
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  unfold measure points
  rw [rep,sum_completeEdges_eq_sum_fin_edgePairs n]
  conv_rhs => rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  conv_lhs => rw [←List.map_get_finRange (edgePairs n),List.map_map]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  let e := (edgePairs n).get j
  have bounds := mem_edgePairs_prod.mp (List.get_mem (edgePairs n) j)
  let u : Fin n := ⟨e.1,bounds.1.trans bounds.2⟩
  let v : Fin n := ⟨e.2,bounds.2⟩
  change contribution (n,cs,xs) p (u.val,v.val) = f s(u,v)
  rw [contribution]
  exact if_congr (outside_iff hu hk u v) rfl rfl

end Reservations.Paper.Cable.Market
#print axioms Reservations.Paper.Cable.Market.measure_eq
