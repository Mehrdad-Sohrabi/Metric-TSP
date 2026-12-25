import CloudFlexCashTime
import CloudBlockRetail
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Comparing the minimum tracked kit with the manuscript's cash offer

The scanner need not compute the value of the soft strategy. The
printed outlay determines the preferred permissible alternative.
-/
namespace Reservations.Paper.Basis.ScanPrice.Cash
open Finset TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Graphic Paths.Search Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1950000
set_option maxRecDepth 11300

def quote (z : Tender) (K : Cells) : Retail.Quote := (issue z K).swap
def offers (z : Tender) (K : Cells) (quiet : Bool) :=
  if quiet then [Cash.quote z K] else []

abbrev requestCode := encPair queryCode encBool

section
attribute [local irreducible] encList encPair encRat encNat encBool encUnary issue

theorem quote_poly :
    ComputableInPolyTime (fun p : Tender × Cells => Cash.quote p.1 p.2)
      queryCode Retail.quoteCode :=
  issue_poly.snd'.prod issue_poly.fst'

theorem offers_poly :
    ComputableInPolyTime (fun p : (Tender × Cells) × Bool => offers p.1.1 p.1.2 p.2)
      requestCode (encList Retail.quoteCode) := by
  have a := quote_poly.comp (fst queryCode encBool)
  have row := (ComputableInPolyTime.cons Retail.quoteCode).comp (a.prod (const []))
  exact ComputableInPolyTime.ite (snd queryCode encBool) row (const [])
end

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}
    {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}
    {σ : Equiv.Perm (Fin q.final.card)} {z : Tender} {K : Cells}
    {T : Labels q.final.card} {l : Label q.final.card → Label n} {J : Finset (Piece n)}
    {bid : ℚ × Basis.Slip} {quiet : Bool}

theorem Certificate.filed (h : Certificate S J T l bid) (no : ¬(J ∩ A.edits G).Nonempty) :
    ∃ D : P.Alternative A G J, Retail.Filed D bid.swap ∧ D.ends = 0 := by
  let D := PriceRun.Alternative.tracked (P:=P) no (h.legal.plain G)
  refine ⟨D,⟨h.coded,?_⟩,?_⟩
  · simp only [Retail.outlay,D,PriceRun.Alternative.tracked,Prod.snd_swap,h.amount,
      charge_no_test,cost_copies,← sum_add_distrib,charge]
  simp [D,PriceRun.Alternative.ends,PriceRun.Alternative.tracked,copies_as_sum]

theorem Certificate.positive (h : Certificate S J T l bid) (pos : 0 < P.cash A G J) :
    ¬(J ∩ A.edits G).Nonempty ∧
      R.price*P.bestOffer A G J + P.cash A G J ≤ Retail.budget P J - (bid.1:ℝ) := by
  have mem : P.cash A G J ∈ insert 0 (P.treeOffers A G J) := max'_mem _ _
  obtain ⟨⟨Y,k⟩,ok,eq⟩ := mem_image.mp ((mem_insert.mp mem).resolve_left (ne_of_gt pos))
  obtain ⟨_,no,tree⟩ := mem_filter.mp ok
  have low := h.optimal tree
  change Retail.budget P J - ((∑ e ∈ Y, charge S (k e)) + R.price*P.bestOffer A G J) =
    P.cash A G J at eq
  exact ⟨no,by linarith only [eq,low]⟩

theorem Certificate.cash_eq (h : Certificate S J T l bid) (no : ¬(J ∩ A.edits G).Nonempty) :
    P.cash A G J = max 0 (Retail.budget P J - ((bid.1:ℝ) + R.price*P.bestOffer A G J)) := by
  apply le_antisymm
  · rcases le_or_gt (P.cash A G J) 0 with hn|hp
    · exact hn.trans (le_max_left _ _)
    exact le_max_of_le_right (by linarith only [(h.positive hp).2])
  apply max_le (P.cash_nn A G J)
  rw [h.amount]
  exact P.cash_ge A G no h.legal

theorem offers_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hk : reads n K = J) (hj : J ∈ q.blocks.blocks)
    (flag : quiet = true ↔ ¬(J ∩ A.edits G).Nonempty) :
    Retail.Extra P A G J (offers z K quiet) ∧
    (0 < P.cash A G J → ∃ w ∈ offers z K quiet,
      R.price*P.bestOffer A G J + P.cash A G J ≤ Retail.budget P J - (w.2:ℝ)) := by
  obtain ⟨T,l,hc⟩ := issue_spec h sz hk hj
  have printed (w) (hw : w ∈ offers z K quiet) : quiet = true ∧ w = Cash.quote z K := by
    unfold offers at hw
    split at hw
    · exact ⟨by assumption,List.mem_singleton.mp hw⟩
    exact False.elim (List.not_mem_nil hw)
  constructor
  · constructor
    · intro w hw
      obtain ⟨yes,rfl⟩ := printed w hw
      exact hc.filed (P:=P) (flag.mp yes)
    exact fun w hw => flag.mp (printed w hw).1
  intro pos
  obtain ⟨no,paid⟩ := hc.positive pos
  exact ⟨Cash.quote z K,by simp [offers,flag.mpr no],paid⟩

end
end Reservations.Paper.Basis.ScanPrice.Cash
#print axioms Reservations.Paper.Basis.ScanPrice.Cash.offers_spec
#print axioms Reservations.Paper.Basis.ScanPrice.Cash.offers_poly

