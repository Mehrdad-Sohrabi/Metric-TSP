import CloudJointCosts
import CloudJointPurchase
import CloudJointSourceTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Prescribed quotient purchases from rational instance data -/
noncomputable section
namespace Reservations.Paper.Cable.Market
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Assembly.Discount.Cutoff.Quotient
open Assembly.Discount.Cutoff.Quotient.Listing
set_option maxHeartbeats 300000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}

structure Instance (L : d.Schedules hx) (i : Fin L.m) (G : Grouping L i)
    (s : Supply) : Prop where
  size : s.1.1.1 = n
  costs : edgeVec n s.1.1.2.1 = c
  masses : edgeVec n s.1.1.2.2 = x
  top : (s.1.2.1:ℝ) = L.topPrice i
  left : Side (L.U i) s.1.2.2.1
  right : Side (L.V i) s.1.2.2.2
  pieces : ∃ (l : List (Piece n)) (sets : Piece n → City),
    (l : Multiset (Piece n)) = G.pieces.val ∧
    (∀ K ∈ G.pieces, Side K (sets K)) ∧ s.2 = l.map sets

theorem surveyed (W : Realized L T) (G : Grouping L i) (s : Supply)
    (instanceData : Instance L i G s) :
    Purchase W G (chosenSlot W G) (chosenExtras W G) ∧
    MatchesSlot W (chosenSlot W G) (chosenExtras W G) (orderFrom s) := by
  obtain ⟨⟨⟨m,cs,xs⟩,p⟩,cities⟩ := s
  obtain ⟨size,price,mass,limit,left,right,⟨l,sets,all,ok,entries⟩⟩ := instanceData
  change m = n at size
  subst m
  change cities = l.map sets at entries
  subst cities
  have valid (e f : Label n) : vector n cs e ≤ vector n cs f ↔ c e ≤ c f := by
    change edgeVec n cs = c at price
    rw [←Rat.cast_le (K:=ℝ),vector_cast,vector_cast,price]
  have ranking (U C V D : Piece n) :
      points xs U C ≤ points xs V D ↔ value x U C ≤ value x V D := by
    change edgeVec n xs = x at mass
    rw [←Rat.cast_le (K:=ℝ),points_cast,points_cast,mass]
  exact purchase_spec W G _ _ valid ranking
    (catalog_correct (xs:=xs) (p:=p) price limit W G left right l sets all ok)

end Reservations.Paper.Cable.Market
#print axioms Reservations.Paper.Cable.Market.surveyed
#print axioms Reservations.Paper.Cable.Market.orderFrom_poly
