import CloudFlexCashParts
import CloudBlockOffer
import CloudBlockFork
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A fork ticket keeps the remote links and buys two new ones -/
namespace Reservations.Paper.Basis.Pendant
open Finset TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP ScanPrice
set_option maxHeartbeats 2950000
set_option maxRecDepth 11500

abbrev Cart := Tender × List Row
abbrev Task := Arc × Arc × Arc × Cell

def cards (d : Cart) (t : Task) : Cable.Source :=
  (Cash.backup d.1.1.1.1.1.1 d.2 t.1,t.1.1,Receipt.pairs t.1.1 t.2.2.2)

def retains (d : Cart) (p : Arc) : Rows × ℚ :=
  Cash.keep d.1 (d.2.filter (Cash.away d.1.1.1.1.1.1 p.1))

def packet (d : Cart) (t : Task) : Retail.Quote :=
  let old := retains d t.1
  let a := Cash.purchase d.1 t.2.1
  let b := Cash.purchase d.1 t.2.2.1
  let r := cards d t
  ((old.1 ++ [a.1,b.1],[r]),old.2 + (a.2+b.2) + Cash.testFee d.1 r)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}
    {P : PriceRun S B} {σ : Equiv.Perm (Fin q.final.card)} {z : Tender}
    {D : List Row} {t : Task}
    {U W V Y X Z L H : Piece n} {J : Finset (Piece n)} {N : Finset (Piece n)}

def oldPrice (P : PriceRun S B) (E : Labels q.final.card) :=
  RecursiveTSP.Pricing.cost c (copies E P.labels) +
    RecursiveTSP.Pricing.cost (fun a => R.price*S.tracking a) (copies (E \ P.stopped) P.labels)

structure Prints (P : PriceRun S B) (E : Labels q.final.card) (r : Rule n) (b m : Label n)
    (w : Retail.Quote) : Prop where
  codes : Codes (copies E P.labels + ({b}+{m}),{r}) w.1
  price : (w.2:ℝ) = oldPrice P E + RecursiveTSP.Pricing.cost P.replacementPrice ({b}+{m}) +
    Rule.fee c x r

theorem plan_partial (h : Sections.Plan P J D) : Cash.Partial P (q.portion P.tree J) D :=
  ⟨inter_subset_left,h⟩

theorem pair_cost (P : PriceRun S B) (b m : Label n) :
    RecursiveTSP.Pricing.cost P.replacementPrice ({b}+{m}) =
      Cash.charge S b + Cash.charge S m := by
  simp [RecursiveTSP.Pricing.cost,PriceRun.replacementPrice,Cash.charge]

theorem packet_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hj : J ∈ q.blocks.blocks) (hd : Sections.Plan P J D)
    (adj : (q.indexed (q.portion P.tree J)).Adj U W)
    (hu : members n t.1.1 = U) (hw : members n t.1.2 = W)
    (hv : members n t.2.1.1 = V) (hy : members n t.2.1.2 = Y)
    (hx : members n t.2.2.1.1 = X) (hz : members n t.2.2.1.2 = Z)
    (ha : V ∈ J) (hb : Y ∈ J) (hc : V ≠ Y)
    (hd' : X ∈ J) (he : Z ∈ J) (hf : X ≠ Z)
    (hs : Side (N.biUnion id) t.2.2.2) :
    ∃ b ∈ betweenEdges V Y, ∃ m ∈ betweenEdges X Z,
      Prints P (q.restEdges (q.portion P.tree J) U)
        ⟨U,Region.Schedule.offers U N,P.labels (q.strand U W)⟩ b m (packet (z,D) t) ∧
      ∀ b' ∈ betweenEdges V Y, ∀ m' ∈ betweenEdges X Z,
        RecursiveTSP.Pricing.cost P.replacementPrice ({b}+{m}) ≤
          RecursiveTSP.Pricing.cost P.replacementPrice ({b'}+{m'}) := by
  let r : Rule n := ⟨U,Region.Schedule.offers U N,P.labels (q.strand U W)⟩
  have rest := (plan_partial hd).rest hu
  have eq : retains (z,D) t.1 = Cash.keep z (D.filter (Cash.away n t.1.1)) := by
    simp only [retains,sz]
  have stored : Basis.Card r (cards (z,D) t) := by
    rw [cards]
    simp only [sz]
    exact ⟨Cash.backup_spec (plan_partial hd) hu hw adj,Cash.side hu,
      Receipt.pairs_spec (Cash.side hu) hs⟩
  obtain ⟨old,price⟩ := Cash.keep_spec h sz rest
  obtain ⟨b,hit,nm,pb,cheap⟩ := Cash.purchase_spec h sz hj ha hb hc hv hy
  obtain ⟨m,hit',nm',pm,cheap'⟩ := Cash.purchase_spec h sz hj hd' he hf hx hz
  refine ⟨b,hit,m,hit',⟨?_,?_⟩,?_⟩
  · simp only [packet,eq]
    exact ⟨old.append (.add nm (.add nm' .nil)),.cons stored .nil⟩
  · simp only [packet,eq,Rat.cast_add,price,pb,pm,Cash.testFee_eq h sz stored,
      oldPrice,pair_cost,r]
  intro b' hb m' hm
  rw [pair_cost,pair_cost]
  exact add_le_add (cheap b' hb) (cheap' m' hm)

end
end Reservations.Paper.Basis.Pendant
#print axioms Reservations.Paper.Basis.Pendant.packet_spec

