import Reservations.CloudKruskalPurchase
import CloudJointSurvey
import CloudJointMarketTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Agreement of the prescribed policy with its machine records -/
noncomputable section
namespace Reservations.Paper.Cable.Market
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Bands.Schedules.Realized
open Assembly.Discount.Cutoff Assembly.Discount.Cutoff.Quotient
open Assembly.Discount.Cutoff.Quotient.Listing
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n}
  {B : Book} {l : List (Piece n)} {encode : Piece n → Line}

theorem exact_policy (W : Realized L T) (A : Finset (Fin L.m)) (ext : Fin L.m → Label n)
    (i : Fin L.m) (cost : Label n → ℚ) (score : Piece n → Piece n → ℚ)
    (valid : ∀ e f, cost e ≤ cost f ↔ c e ≤ c f)
    (ranking : ∀ U C V D, score U C ≤ score V D ↔ value x U C ≤ value x V D)
    (book : Catalog (table W (quotient L A ext i) cost score) l encode B) :
    Purchase W (quotient L A ext i) (W.order A ext i) (W.more A ext i) ∧
    MatchesSlot W (W.order A ext i) (W.more A ext i) (buy B) :=
  purchase_spec W _ cost score valid ranking book

theorem policy_from_vectors (W : Realized L T) (A : Finset (Fin L.m)) (ext : Fin L.m → Label n)
    (i : Fin L.m) (s : Supply) (ok : Instance L i (quotient L A ext i) s) :
    Purchase W (quotient L A ext i) (W.order A ext i) (W.more A ext i) ∧
    MatchesSlot W (W.order A ext i) (W.more A ext i) (orderFrom s) :=
  surveyed W _ s ok

end Reservations.Paper.Cable.Market
#print axioms Reservations.Paper.Cable.Market.exact_policy
#print axioms Reservations.Paper.Cable.Market.buy_poly
#print axioms Reservations.Paper.Cable.Market.policy_from_vectors
#print axioms Reservations.Paper.Cable.Market.orderFrom_poly
