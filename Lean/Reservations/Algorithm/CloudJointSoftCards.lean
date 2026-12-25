import CloudJointSoftRepair
import CloudSoftRecord
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recovering each selected reservation in the winner order -/
namespace Reservations.Paper.Basis.ScanPrice.Desk
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP
open Paths.Graphic Paths.Search Exposure Residual
set_option maxHeartbeats 2150000
set_option maxRecDepth 9700

def stubs (z : Tender) (K : Cells) (T : List Row) (F : Cells) (L : List Ribbon.Item) :=
  let v := z.1.1.1
  let t := ((v.1.1,Sections.links T),K)
  L.map fun a => ticket z a.1 (Ribbon.selectedLabels v t F L a)

def fee (z : Tender) (rows : List Cable.Source) := (rows.map (Cash.testFee z)).sum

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

theorem cards_list {α : Type} {X : List α} {f : α → Rule n} {g : α → Cable.Source}
    (hs : ∀ a ∈ X, Basis.Card (f a) (g a)) :
    Cards ((X.map f : List (Rule n)) : Multiset (Rule n)) (X.map g) := by
  induction X with
  | nil => exact .nil
  | cons a X ih =>
    exact .cons (hs a List.mem_cons_self)
      (ih fun b hb => hs b (List.mem_cons_of_mem _ hb))

theorem list_rules (pr : Ribbon.Printed b L) (f : Piece n → Rule n) :
    b.selected.val.map f = ((L.map fun a => f (M a.1) : List (Rule n)) : Multiset (Rule n)) := by
  have eq : (L.map fun a => M a.1).toFinset = b.selected := by
    simpa only [reads,List.map_map,Function.comp_def] using pr.selected
  rw [←eq,List.toFinset_val,List.dedup_eq_self.mpr pr.clean,Multiset.map_coe,List.map_map]
  rfl

theorem lines (hj : J ∈ q.blocks.blocks) (hk : reads n K = J) (ht : Sections.Plan P J T) :
    Ribbon.Lines n (Sections.links T) K (q.indexed (q.portion P.tree J)) J :=
  ⟨ht.presents,hk,(P.atTree hj).connect,q.indexed_forest (P.atTree hj).forest.acyclic⟩

theorem cards (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hj : J ∈ q.blocks.blocks) (hk : reads n K = J) (ht : Sections.Plan P J T)
    {a : q.HardChoice (q.portion P.tree J) J} (release : a.Release)
    (pr : Ribbon.Printed a L) (safe : ∀ V ∈ a.selected, a.after V ∉ reads n F) :
    Cards (a.selected.val.map (release.rule (reads n F) P.labels)) (stubs z K T F L) := by
  rw [list_rules pr]
  refine cards_list (fun w hw => ?_)
  refine ticket_spec h sz (P.atTree hj) release (pr.mem hw) (safe _ (pr.mem hw)) ?_
  have full : z.1.1.1 = ((n,z.1.1.1.1.2.1,z.1.1.1.1.2.2),z.1.1.1.2) :=
    Prod.ext (Prod.ext sz rfl) rfl
  rw [full]
  exact pr.selectedLabels_eq h.status (lines hj hk ht) (P.atTree hj) hw F

theorem fee_eq (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    {tests : Multiset (Rule n)} {rows : List Cable.Source} (ok : Cards tests rows) :
    (fee z rows:ℝ) = (tests.map (Rule.fee c x)).sum := by
  unfold fee
  induction ok with
  | nil => simp
  | cons hr _ ih =>
    rw [List.map_cons,List.sum_cons,Rat.cast_add,Cash.testFee_eq h sz hr,
      Multiset.map_cons,Multiset.sum_cons,ih]

end
end Reservations.Paper.Basis.ScanPrice.Desk
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.cards
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.fee_eq
