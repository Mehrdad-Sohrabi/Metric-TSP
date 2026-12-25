import CloudJointSoftEdges
import CloudJointSoftFiled
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Paid packages from a retained row list, extra edges and reservation cards -/
namespace Reservations.Paper.Basis.ScanPrice.Desk
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP
open Paths.Graphic Paths.Search Exposure Residual
set_option maxHeartbeats 2150000
set_option maxRecDepth 9700

def face (z : Tender) (e : Index) :=
  Cash.baseFee z (Cash.toPosition z.1.1.1.1.1 e)

def packet (z : Tender) (T : List Row) (E : Rows) (rows : List Cable.Source) : Retail.Quote :=
  let k := Cash.keep z T
  ((k.1 ++ E,rows),k.2 + (E.map (face z)).sum + fee z rows)

def bare (z : Tender) (T : List Row) := packet z T [] []

def normal (z : Tender) (K : Cells) (T : List Row) (L : List Ribbon.Item) :=
  packet z (residual z.1.1.1.1.1 T L) [] (stubs z K T [] L)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {A : RegionalDirections B P.tree} {G : Edges n}
    {σ : Equiv.Perm (Fin q.final.card)} {z : Tender}
    {u : Cell} {K F : Cells} {H : Labels q.final.card} {J : Finset (Piece n)}
    {l : Label q.final.card → Label n} {b : q.HardChoice H J}
    {L : List Ribbon.Item} {T : List Row} {U V p t : Piece n}
    {e : Label q.final.card} {r : Row}
local notation "M" => members n

open PriceRun
theorem face_eq (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    {Y : Edges n} {E : Rows} (ok : Copies Y E) :
    ((E.map (face z)).sum:ℝ) = RecursiveTSP.Pricing.cost c Y := by
  induction ok with
  | nil => simp [RecursiveTSP.Pricing.cost]
  | cons i j _ ih =>
    have name : Names s(i,j) (i.val,j.val) := ⟨i,j,rfl,rfl⟩
    have eq : (face z (i.val,j.val):ℝ) = c s(i,j) := by
      rw [face,sz,Cash.toPosition_eq name,Cash.baseFee_eq h sz name]
    rw [List.map_cons,List.sum_cons,Rat.cast_add,ih,eq]
    simp [RecursiveTSP.Pricing.cost]

theorem packet_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    {D : P.Decision A G J} {Y : Edges n} {E : Rows} {rows : List Cable.Source}
    (kept : Cash.Partial P H T) (extra : Copies Y E) (st : Cards D.kit.2 rows)
    (links : D.kit.1 = copies H P.labels + Y) (pay : D.pay = H \ P.stopped) :
    Retail.Filed (Alternative.ofDecision D) (packet z T E rows) := by
  obtain ⟨edge,amount⟩ := Cash.keep_spec h sz kept
  refine ⟨⟨?_,st⟩,?_⟩
  · change Copies D.kit.1 ((Cash.keep z T).1 ++ E)
    rw [links]
    exact edge.append extra
  change (((Cash.keep z T).2 + (E.map (face z)).sum + fee z rows:ℚ):ℝ) =
    Charge c c x D.kit + RecursiveTSP.Pricing.cost (fun b => R.price * S.tracking b) (copies D.pay P.labels)
  rw [Rat.cast_add,Rat.cast_add,amount,face_eq h sz extra,fee_eq h sz st,
    Route.charge_eq,links,pay,cost_add]
  ring

theorem bare_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) (ht : Sections.Plan P J T)
    (hc : J ∉ q.cyclic) (hn : ¬ (J ∩ A.edits G).Nonempty) :
    Retail.Standard P A G J (bare z T) := by
  let D := P.uneditedChoice A G hj hn Subset.rfl ((P.atTree hj).plain G) rfl
  have file : Retail.Filed (Alternative.ofDecision D) (bare z T) :=
    packet_spec h sz (portion ht) .nil .nil (add_zero _).symm rfl
  apply Retail.noncyclic_standard file hx hc hn
  refine le_trans ?_ D.covers
  change 0 ≤ P.credit J (copies (q.portion P.tree J) P.labels,0)
  simp [credit,Route.charge_eq,cost_copies]

theorem normal_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hk : reads n K = J) (ht : Sections.Plan P J T) (hn : ¬(J ∩ A.edits G).Nonempty)
    {a : q.HardChoice (q.portion P.tree J) J} (release : a.Release)
    (pr : Ribbon.Printed a L) (par : ∀ V ∈ a.selected, Even (crossings V G))
    (opt : ∀ (b' : q.HardChoice (q.portion P.tree J) J) (r' : b'.Release),
      (∀ V ∈ b'.selected, Even (crossings V G)) → P.softScore r' ∅ ≤ P.softScore release ∅) :
    Retail.Standard P A G J (normal z K T L) := by
  have hb := (mem_filter.mp hj).1
  let D := P.uneditedChoice A G hb hn release.kept (release.valid hj (P.atTree hb) par) rfl
  have file : Retail.Filed (Alternative.ofDecision D) (normal z K T L) := by
    have st := cards (F:=[]) h sz hb hk ht release pr (by simp [reads])
    rw [show reads n [] = ∅ by simp [reads]] at st
    rw [normal,sz]
    exact packet_spec h sz (residual_spec ht release pr) .nil st (add_zero _).symm rfl
  refine Retail.ordinary_standard file hx hj hn release opt (le_trans ?_ (D.successor release sdiff_subset))
  exact add_le_add (le_sub_iff_add_le'.mpr (release.credit hc hx (P.atTree hb))) le_rfl

end
end Reservations.Paper.Basis.ScanPrice.Desk
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.bare_spec
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.normal_spec
