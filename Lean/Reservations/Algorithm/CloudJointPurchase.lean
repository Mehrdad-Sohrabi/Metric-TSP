import CloudJointSale
import Reservations.CloudJointPolicy
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The prescribed slot and the binary shop receipt agree

Integer ranks and exact rational values are both valid shop inputs
provided they preserve all comparisons, including ties. The theorem
covers principal selection, orientation, both ordinary links, and
every extra purchase. -/
noncomputable section
namespace Reservations.Paper.Cable.Market
open Assembly.Discount.Cutoff Assembly.Discount.Cutoff.Quotient
open Assembly.Discount.Cutoff.Quotient.Listing
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 340000
set_option maxRecDepth 8200
attribute [local irreducible] winner cheapest best low

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  (W : Realized L T) (G : Grouping L i)
  {B : Book} {l : List (Piece n)} {encode : Piece n → Line}
  (cost : Label n → ℚ) (score : Piece n → Piece n → ℚ)
  (valid : ∀ e f, cost e ≤ cost f ↔ c e ≤ c f)
  (ranking : ∀ U C V D, score U C ≤ score V D ↔ value x U C ≤ value x V D)

structure MatchesSlot (D : Slot L i) (Y : Labels n) (q : Sale) : Prop where
  first : q.1 = bits D.U
  second : q.2.1 = bits D.V
  principal : q.2.2.1 = bits D.C
  mate : D.mate = W.plan.a i
  link : Names D.link q.2.2.2.1
  swap : Names D.swap q.2.2.2.2.1
  extras : Copies Y.val q.2.2.2.2.2

include valid ranking in
theorem purchase_spec (book : Catalog (table W G cost score) l encode B) :
    Purchase W G (chosenSlot W G) (chosenExtras W G) ∧
    MatchesSlot W (chosenSlot W G) (chosenExtras W G) (buy B) := by
  obtain ⟨C,hC,sub⟩ := G.primary
  obtain ⟨both,_⟩ := principal_ok W sub
  let Q := table W G cost score
  have live : Q.offers.Nonempty :=
    ⟨(L.U i,C),mem_product.mpr ⟨mem_insert_self ..,mem_filter.mpr ⟨hC,both⟩⟩⟩
  have touch : ∀ K ∈ Q.pieces, (Q.available Q.U K ∪ Q.available Q.V K).Nonempty :=
    G.touches
  obtain ⟨u,v,k,m,e,g,ok⟩ := chosen_fields W G
  have eq := receipt_ranked W G cost score valid ranking
  have cnt : (table W G cost score).receipt.extras.card =
      (Q.pieces.erase (table W G cost score).receipt.C).card := by
    rw [eq,←k]
    exact ok.count
  have sale := buy_spec touch book live cnt
  rw [eq] at sale
  refine ⟨ok,?_,?_,?_,m,?_,?_,sale.extras⟩
  · rw [u];exact sale.first
  · rw [v];exact sale.second
  · rw [k];exact sale.principal
  · rw [e];exact sale.link
  rw [g];exact sale.swap

end Reservations.Paper.Cable.Market
#print axioms Reservations.Paper.Cable.Market.purchase_spec
