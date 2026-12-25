import CloudFlexCashRuleTime
import CloudKeepOpenLabels
import CloudJointMarketTime
import Reservations.PathSoftMenu
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing the repair label in a soft reservation

Each menu is flattened once and all unordered city pairs across the
two sides of the resulting cut are considered. The minimum-cost
comparison uses the same symmetric index as the connector shop. -/
namespace Reservations.Paper.Basis.ScanPrice.Desk
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP
open Assembly.Discount.Cutoff.Quotient.Listing
set_option maxHeartbeats 1950000
set_option maxRecDepth 9500

def lot (z : Tender) (u : Cell) (D : Cells) : Item :=
  (z.1.1.1,u,D.flatten)

def prices (z : Tender) (u : Cell) (D : Cells) : Cable.Market.Quotes :=
  (sale (lot z u D)).map fun e => (Cash.baseFee z e,e)

def backup (z : Tender) (u : Cell) (D : Cells) : Index :=
  Cable.Market.low (prices z u D)

def ticket (z : Tender) (u : Cell) (D : Cells) : Cable.Source :=
  (backup z u D,u,sale (lot z u D))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed}
    {σ : Equiv.Perm (Fin q.final.card)} {z : Tender}
    {u : Cell} {D : Cells} {H : Labels q.final.card} {J F : Finset (Piece n)}
    {l : Label q.final.card → Label n} {b : q.HardChoice H J}

def current (c : Vec n) (e : Label n) (p : Cable.Market.Quote) :=
  (p.1:ℝ) = c e ∧ Names e p.2

theorem backup_named (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    {U V : Piece n} (ok : Pairs.MarketFor U V (lot z u D)) (k : Label n) :
    Names (cheapest c (betweenEdges U V) k) (backup z u D) := by
  have rep : Cable.Market.Represents (current c) (betweenEdges U V) (prices z u D) := by
    constructor
    · intro a ha
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
      have range := (List.mem_filter.mp he).1
      rw [ok.size] at range
      obtain ⟨lt,hi⟩ := mem_edgePairs_prod.mp range
      let i : Fin n := ⟨_,lt.trans hi⟩
      let j : Fin n := ⟨_,hi⟩
      have name : Names s(i,j) e := ⟨i,j,rfl,rfl⟩
      exact ⟨s(i,j),((ok.sale_iff i j).mp he).2,Cash.baseFee_eq h sz name,name⟩
    intro e he
    obtain ⟨i,j,ha,rfl⟩ := ok.occurs he
    have name : Names s(i,j) (i.val,j.val) := ⟨i,j,rfl,rfl⟩
    exact ⟨_,List.mem_map_of_mem ha,Cash.baseFee_eq h sz name,name⟩
  have cmp : ∀ x p y t, current c x p → current c y t →
      (Cable.Market.cheaper (p,t) = true ↔ toLex (OrderDual.toDual (c x),Paths.Graphic.Scan.number x) <
        toLex (OrderDual.toDual (c y),Paths.Graphic.Scan.number y)) := by
    rintro x p y t ⟨hp,i,j,rfl,eq⟩ ⟨ht,r,s,rfl,eq'⟩
    simp only [Cable.Market.cheaper,eq,eq',tie_eq,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,Prod.Lex.lt_iff,ofLex_toLex,← hp,← ht]
    change _ ↔ ((t.1:ℝ) < (p.1:ℝ) ∨ (p.1:ℝ) = (t.1:ℝ) ∧ _)
    rw [Rat.cast_lt,Rat.cast_inj]
  exact (Cable.Market.best_spec rep ok.hit Paths.Graphic.Scan.number_inj cmp k (0,0,0)).2

theorem market (sz : z.1.1.1.1.1 = n) (hu : members n u ∈ q.final)
    {M : Finset (Piece n)} (hd : reads n D = M) (sub : M ⊆ q.neighbors (members n u))
    (ne : (offers (members n u) M).Nonempty) :
    Pairs.MarketFor (members n u) (M.biUnion id) (lot z u D) := by
  refine ⟨sz,rfl,?_,?_,ne⟩
  · exact (Pairs.flatten_eq D).trans (congrArg (fun X => X.biUnion id) hd)
  refine disjoint_left.mpr fun i hi h' => ?_
  obtain ⟨V,hv,hi'⟩ := mem_biUnion.mp h'
  have hV := q.neighbors_mem (sub hv)
  exact disjoint_left.mp (R.children_disjoint (q.final_sub hu) (q.final_sub hV.1)
    hV.2.ne) hi hi'

theorem backup_eq (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (tree : q.OnTree H J l) (r : b.Release)
    (hu : members n u ∈ b.selected) (hn : b.after (members n u) ∉ F)
    (hd : reads n D = b.allowed F (members n u)) :
    Names (r.repair F l (members n u)) (backup z u D) ∧
    (Cash.baseFee z (backup z u D) : ℝ) = c (r.repair F l (members n u)) := by
  have ok := market sz (q.ordinary_final (b.ordinary _ hu)) hd (filter_subset _ _)
    ⟨_,(r.backup F tree hu hn).1⟩
  have named : Names (r.repair F l (members n u)) (backup z u D) :=
    backup_named h sz ok _
  exact ⟨named,Cash.baseFee_eq h sz named⟩

theorem ticket_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (tree : q.OnTree H J l) (r : b.Release)
    (hu : members n u ∈ b.selected) (hn : b.after (members n u) ∉ F)
    (hd : reads n D = b.allowed F (members n u)) :
    Basis.Card (r.rule F l (members n u)) (ticket z u D) := by
  have ok := market sz (q.ordinary_final (b.ordinary _ hu)) hd (filter_subset _ _)
    ⟨_,(r.backup F tree hu hn).1⟩
  exact ⟨(backup_eq h sz tree r hu hn hd).1,fun i => mem_members.symm,ok.menu⟩

end
end Reservations.Paper.Basis.ScanPrice.Desk
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.backup_eq
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.ticket_spec
