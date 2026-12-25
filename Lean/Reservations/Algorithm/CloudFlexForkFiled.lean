import CloudFlexForkPacket
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Validity and price of a printed two-link replacement -/
noncomputable section
namespace Reservations.Paper.Basis.Pendant
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP ScanPrice
open Bands.Region.Step Residual SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}
    {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}
    {U W : Piece n} {J : Finset (Piece n)} {M : Labels n}
    {E : Labels q.final.card} {r : Rule n} {b m b' m' : Label n}
    {w : Retail.Quote} {v : ℝ}

theorem Prints.filed (showing : Prints P E r b m w)
    (hj : J ∈ q.blocks.blocks) (no : ¬(J ∩ A.edits G).Nonempty)
    (he : E ⊆ q.portion P.tree J)
    (valid : q.BlockKit J G (copies E P.labels + ({b}+{m}),{r})) :
    ∃ D : P.Alternative A G J, Retail.Filed D w ∧ D.ends = 0 := by
  let D : P.Alternative A G J := {
    kit := (copies E P.labels + ({b}+{m}),{r})
    keep := copies (E \ P.stopped) P.labels + ({b}+{m})
    free := E ∩ P.stopped
    index := P.labels
    valid := valid
    split := by rw [add_right_comm,split_copies]
    sub := inter_subset_left.trans (he.trans inter_subset_right)
    forest := isAcyclic_of_subset (inter_subset_left.trans he) (P.atTree hj).forest.acyclic
    belongs := fun _ h => (P.atTree hj).label _ (he (mem_inter.mp h).1)
    active := fun h => False.elim (no h)
    change := fun ⟨_,h⟩ => False.elim ((mem_sdiff.mp h).2 (mem_inter.mp (mem_sdiff.mp h).1).2)
    single := card_le_one.mpr fun _ h => False.elim
      ((mem_sdiff.mp h).2 (mem_inter.mp (mem_sdiff.mp h).1).2)
  }
  refine ⟨D,⟨showing.codes,?_⟩,?_⟩
  · rw [showing.price,pair_cost]
    simp only [oldPrice,Cash.charge,Retail.outlay,D,Route.charge_eq,cost_add,
      Multiset.map_singleton,Multiset.sum_singleton]
    simp only [RecursiveTSP.Pricing.cost,Multiset.map_singleton,Multiset.sum_singleton]
    ring
  refine sum_eq_zero fun V hv => Nat.cast_eq_zero.mpr (Route.quiet fun i hi => ?_)
  obtain ⟨e,hm,rfl⟩ := mem_copies.mp hi
  exact P.quiet A G hv (mem_inter.mp hm).2 (D.belongs _ hm)

theorem oldPrice_le (P : PriceRun S B) (he : E ⊆ P.tree) :
    oldPrice P E ≤ ∑ e ∈ E, P.currentPrice e := by
  rw [oldPrice,cost_copies,cost_copies]
  simp only [PriceRun.currentPrice,sum_add_distrib]
  apply add_le_add le_rfl
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show E \ P.stopped ⊆ E from sdiff_subset) (fun e _ _ => P.surchargeAt_nn e))
  exact sum_le_sum fun i hi => (P.surchargeAt_eq
    (he (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2).ge

theorem Prints.paid
    (showing : Prints P (q.restEdges (q.portion P.tree J) U)
      ⟨U,M,P.labels (q.strand U W)⟩ b m w)
    (low : RecursiveTSP.Pricing.cost P.replacementPrice ({b}+{m}) ≤
        RecursiveTSP.Pricing.cost P.replacementPrice ({b'}+{m'}))
    (hp : P.fundedFork A G J v U W b' m' M) :
    R.price*P.bestOffer A G J + v ≤ Retail.budget P J - (w.2:ℝ) := by
  have sub : q.restEdges (q.portion P.tree J) U ⊆ q.portion P.tree J := filter_subset _ _
  have cheap := oldPrice_le P (sub.trans inter_subset_left)
  rw [PriceRun.fundedFork,sum_sdiff_eq_sub sub] at hp
  rw [showing.price]
  change _ ≤ (∑ i ∈ q.portion P.tree J, P.currentPrice i) - _
  linarith only [hp,cheap,low]

end Reservations.Paper.Basis.Pendant
#print axioms Reservations.Paper.Basis.Pendant.Prints.filed
#print axioms Reservations.Paper.Basis.Pendant.Prints.paid

