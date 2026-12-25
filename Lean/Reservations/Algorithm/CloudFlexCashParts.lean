import CloudFlexCashRule
import CloudKeepOpenLabels
import CloudJointTariff
import Reservations.PathAdvanceReserve
import Reservations.PathAdvanceLeaf
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Retained links, old backup label and a cheapest replacement -/
namespace Reservations.Paper.Basis.ScanPrice.Cash
open Finset TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP
set_option maxHeartbeats 2250000
set_option maxRecDepth 11000

def away (n : ℕ) (u : Cell) (r : Row) :=
  !(equalCity n u r.1.1.1 || equalCity n u r.1.1.2)
def joint (n : ℕ) (p : Arc) (r : Row) :=
  (!away n p.1 r && !away n p.2 r)
def backup (n : ℕ) (D : List Row) (p : Arc) :=
  ((D.filter (joint n p)).getD 0 default).1.2

def replaceFee (z : Tender) (a : Index) := baseFee z a + premiumFee z a
def purchase (z : Tender) (p : Arc) : Index × ℚ :=
  let b := winner (z.1.1.1,p) (replaceFee z)
  (b,replaceFee z b)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {B : q.BlockTrees} {S : q.PriceSeed}
    {P : PriceRun S B} {σ : Equiv.Perm (Fin q.final.card)} {z : Tender}
    {E : Labels q.final.card} {D : List Row} {r : Row} {e : Label q.final.card}
    {U W : Piece n} {J : Finset (Piece n)} {u : Cell} {p : Arc}

theorem side (hu : members n u = U) : Side U u :=
  fun i => (mem_members (i:=i)).symm.trans (by rw [hu])

theorem away_iff (hu : members n u = U) (hr : RowFor P e r) :
    away n u r = true ↔ U ∉ Sym2.map q.U e := by
  obtain ⟨i,j,rfl,hi,hj⟩ := hr.ends
  rw [away,Bool.not_eq_true',← Bool.not_eq_true,Bool.or_eq_true,equalCity_iff,equalCity_iff,
    hu,hi,hj,Sym2.map_mk,Sym2.mem_iff]

theorem Partial.rest (hd : Partial P E D) (hu : members n u = U) :
    Partial P (q.restEdges E U) (D.filter (away n u)) := by
  let T := E.filter fun e => U ∉ Sym2.map q.U e
  have eq : E ∩ T = q.restEdges E U := inter_eq_right.mpr (filter_subset _ _)
  rw [← eq]
  refine hd.filter _ ?_
  intro a he b hr
  rw [away_iff hu hr,show T = E.filter (fun e => U ∉ Sym2.map q.U e) from rfl,
    mem_filter,and_iff_right he]

theorem joint_iff (hu : members n p.1 = U) (hw : members n p.2 = W)
    (ne : U ≠ W) (hr : RowFor P e r) :
    joint n p r = true ↔ Sym2.map q.U e = s(U,W) := by
  rw [joint,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true',
    ← Bool.not_eq_true,← Bool.not_eq_true,away_iff hu hr,away_iff hw hr,not_not,not_not]
  obtain ⟨i,j,rfl,_,_⟩ := hr.ends
  simp only [Sym2.map_mk,Sym2.mem_iff,Sym2.eq_iff]
  grind

theorem backup_spec (hd : Partial P E D) (hu : members n p.1 = U) (hw : members n p.2 = W)
    (adj : (q.indexed E).Adj U W) :
    Cable.Names (P.labels (q.strand U W)) (backup n D p) := by
  have ne := adj.ne
  obtain ⟨i,j,rfl,rfl,hi⟩ := adj
  obtain ⟨r,hr,rep⟩ := hd.complete (edgeGraph_adj.mp hi).1
  have mem := List.mem_filter.mpr ⟨hr,(joint_iff hu hw ne rep).mpr rfl⟩
  obtain ⟨hit,test⟩ := List.mem_filter.mp (Receipt.head_mem default r mem)
  obtain ⟨a,_,ok⟩ := hd.sound hit
  have eq : a = s(i,j) := Sym2.map.injective q.U_inj ((joint_iff hu hw ne ok).mp test)
  rw [q.strand_eq,← eq]
  exact named ok

theorem replaceFee_eq (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n) (i j : Fin n) :
    (replaceFee z (i.val,j.val):ℝ) = charge S s(i,j) := by
  have nm : Cable.Names s(i,j) (i.val,j.val) := ⟨i,j,rfl,rfl⟩
  rw [replaceFee,Rat.cast_add,baseFee_eq h sz nm,premiumFee_eq h nm,charge]

theorem purchase_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hj : J ∈ q.blocks.blocks) (ua : U ∈ J) (wa : W ∈ J) (ne : U ≠ W)
    (hu : members n p.1 = U) (hw : members n p.2 = W) :
    ∃ b ∈ betweenEdges U W, Cable.Names b (purchase z p).1 ∧
      ((purchase z p).2:ℝ) = charge S b ∧ ∀ a ∈ betweenEdges U W, charge S b ≤ charge S a := by
  have uC := q.final_sub (q.blocks.sub J hj ua)
  have wC := q.final_sub (q.blocks.sub J hj wa)
  obtain ⟨i,hi⟩ := (R.mem_children.mp uC).1.nonempty
  obtain ⟨j,hj'⟩ := (R.mem_children.mp wC).1.nonempty
  have valid : Pairs.MarketFor U W (z.1.1.1,p) :=
    ⟨sz,hu,hw,R.children_disjoint uC wC ne,_,mem_betweenEdges_pair.mpr (.inl ⟨hi,hj'⟩)⟩
  exact valid.cheapest (replaceFee z) (charge S) (replaceFee_eq h sz)

end
end Reservations.Paper.Basis.ScanPrice.Cash
#print axioms Reservations.Paper.Basis.ScanPrice.Cash.backup_spec
#print axioms Reservations.Paper.Basis.ScanPrice.Cash.purchase_spec

