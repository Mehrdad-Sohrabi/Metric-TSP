import CloudJointSource
import CloudJointOffers
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Validity of the quoted link lists and the class survey -/
noncomputable section
namespace Reservations.Paper.Cable.Market
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff Assembly.Discount.Cutoff.Quotient
open Assembly.Discount.Cutoff.Quotient.Listing
set_option maxHeartbeats 650000
set_option maxRecDepth 8100

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {cs xs : List ℚ} {p : Flex.PaidRow} {U K : Piece n} {V : Piece n}
  (price : edgeVec n cs = c)
  (limit : (p.1:ℝ) = L.topPrice i)
  (hu : Side U p.2.1) (hk : Side K p.2.2)
  (sep : Disjoint U K)

include price limit hu hk sep in
theorem passing_iff (u v : Fin n) :
    passing (n,cs,xs) p (u.val,v.val) = true ↔ s(u,v) ∈ ports L i U K := by
  have price' : (edgeEntry n cs u.val v.val:ℝ) = c s(u,v) := by rw [←price];rfl
  simp only [passing,Bool.and_eq_true,across_iff hu hk u v,decide_eq_true_eq,
    ports,Bands.F,RecursiveTSP.Price.low,mem_inter,mem_filter]
  apply and_congr_right
  intro e
  have ne : u ≠ v := by
    rintro rfl
    rcases mem_betweenEdges_pair.mp e with s|s <;> exact disjoint_left.mp sep s.1 s.2
  rw [←Rat.cast_lt (K:=ℝ),limit,price']
  change _ ↔ _ ∧ c s(u,v) < L.topPrice i
  simp [TSPGap.edgeFinset,ne]

include price limit hu hk sep in
theorem prices_correct :
    Represents (LabelCost (vector n cs)) (ports L i U K) (priceList (n,cs,xs) p) := by
  constructor
  · intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    obtain ⟨h,ok⟩ := List.mem_filter.mp he
    obtain ⟨le,lt⟩ := mem_edgePairs_prod.mp h
    let u : Fin n := ⟨e.1,le.trans lt⟩
    let v : Fin n := ⟨e.2,lt⟩
    exact ⟨s(u,v),(passing_iff price limit hu hk sep u v).mp ok,rfl,u,v,rfl,rfl⟩
  have buy (u v : Fin n) (lt : u < v) (ok : s(u,v) ∈ ports L i U K) :
      ∃ r ∈ priceList (n,cs,xs) p, LabelCost (vector n cs) s(u,v) r := by
    have h := mem_edgePairs.mpr ⟨show u.val < v.val from lt,v.isLt⟩
    have pass := (passing_iff price (xs:=xs) limit hu hk sep u v).mpr ok
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨h,pass⟩,rfl⟩,rfl,u,v,rfl,rfl⟩
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rcases lt_trichotomy u v with lt|rfl|lt
    · exact buy _ _ lt he
    · rcases mem_betweenEdges_pair.mp (mem_inter.mp he).1 with h|h <;>
        exact False.elim (disjoint_left.mp sep h.1 h.2)
    rw [Sym2.eq_swap] at he ⊢
    exact buy _ _ lt he

variable (W : Realized L T) (G : Grouping L i)

include price limit hu hk sep in
theorem bid_spec : Bids (table W G (vector n cs) (points xs)) U K (bid ((n,cs,xs),p)) :=
  ⟨mask_eq hu,measure_eq hu hk,prices_correct price limit hu hk sep⟩

include price limit in
theorem catalog_correct (left : Side (L.U i) p.2.1) (right : Side (L.V i) p.2.2)
    (l : List (Piece n)) (sets : Piece n → City) (all : (l : Multiset (Piece n)) = G.pieces.val)
    (ok : ∀ K ∈ G.pieces, Side K (sets K)) :
    Catalog (table W G (vector n cs) (points xs)) l
      (fun K => examine ((n,cs,xs),p) (sets K)) (catalog (((n,cs,xs),p),l.map sets)) := by
  refine ⟨all,by rw [catalog,List.map_map];rfl,?_⟩
  intro K hK
  have uh := (end_rest (L:=L) (i:=i) (mem_insert_self ..)).mono_right (G.inside K hK)
  have vh := (end_rest (L:=L) (i:=i) (mem_insert_of_mem (mem_singleton_self _))).mono_right
    (G.inside K hK)
  exact ⟨mask_eq (ok K hK),bid_spec (p:=(p.1,p.2.1,sets K)) price limit left
    (ok K hK) uh W G,bid_spec (p:=(p.1,p.2.2,sets K)) price limit right (ok K hK) vh W G⟩

end Reservations.Paper.Cable.Market
#print axioms Reservations.Paper.Cable.Market.catalog_correct
