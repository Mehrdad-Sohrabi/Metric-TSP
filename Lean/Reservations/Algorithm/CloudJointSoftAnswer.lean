import CloudJointSoftWinner
import CloudJointSoftEngine
import CloudSoftSelected
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The regular response for each actual block of a regional schedule -/
namespace Reservations.Paper.Basis.ScanPrice.Desk
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP
open Paths.Graphic Paths.Search Exposure Residual
set_option maxHeartbeats 2150000
set_option maxRecDepth 9700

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

variable {E : Rows}

theorem edited_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.cyclic) (hk : reads n K = J) (nd : (K.map (members n)).Nodup)
    (ht : Sections.Plan P J T) (hu : M u ∈ J ∩ A.edits G) (copy : Copies G E) :
    Retail.Standard P A G J (edited z K T E u) := by
  obtain ⟨_,ho,odd,_⟩ := A.edited_test G (mem_filter.mp hj).1 hu
  have ok := Basis.Bypass.options_spec h sz hk ht hj ho (mem_inter.mp hu).1
  refine winner (f:=submit z K T E u) hj hu ok (fun w hw => ?_)
  obtain ⟨a,y,left,right,name⟩ := ok.sound w hw
  obtain ⟨m,pr,opt⟩ := Ribbon.optimal_edited h sz ht hk nd hj copy hx a odd left right
  exact eligible h sz hc hx hq ha hj hk ht hu copy a left right name m pr opt

theorem ordinary_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hj : J ∈ q.blocks.blocks) (hk : reads n K = J) (nd : (K.map (members n)).Nodup)
    (ht : Sections.Plan P J T) (hn : ¬ (J ∩ A.edits G).Nonempty) (copy : Copies G E) :
    Retail.Standard P A G J (ordinary z K T E) := by
  have size : J.card = K.length := by
    rw [←hk,reads,List.toFinset_card_of_nodup nd,List.length_map]
  have big : 3 ≤ K.length ↔ J ∈ q.cyclic := by
    rw [←size,cyclic,mem_filter,and_iff_right hj]
    refine ⟨fun m => ?_,fun b => b.size⟩
    rcases q.blocks.cases J hj with a|a
    · rw [a.1] at m
      contradiction
    exact a
  rw [ordinary]
  split
  next h3 =>
    have yes := big.mp h3
    obtain ⟨a,r,pr,par,opt⟩ := Ribbon.optimal_ordinary h sz ht hk nd yes copy
    exact normal_spec h sz hc hx yes hk ht hn r pr par opt
  next h3 => exact bare_spec h sz hx hj ht (mt big.mpr h3) hn

end

noncomputable section
open scoped Classical
open Grid Grid.PriceFamily Sections
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {R : d.Region} {e : Sections.Entry} {G : Edges (n+1)} {es : Rows}
    {P : PriceFamily L (L.quoted (paperChords L))} {A : P.Directions}
    {J : Finset (Piece (n+1))} {b : Sections.Block}

theorem answer_spec (hc : IsMetric c) (hq : (L.localPlan R).Full) (ha : (A R).AllShares)
    (h : EntryFor P A R e) (copy : Copies G es) (order : Canonical (A R) G)
    (hj : J ∈ (L.localPlan R).blocks.blocks) (hb : Named (P.search R) (A R) J b) :
    Retail.Standard (P.search R) (A R) G J (answer e es b) := by
  obtain ⟨σ,hi⟩ := h.info
  rw [answer,serve]
  rcases h.pivots_cases copy order hb hj with ⟨empty,hn⟩ | ⟨u,eq,pivot⟩
  · rw [empty,ite_eq_left (by rfl)]
    exact ordinary_spec hi h.size hc hx hj hb.read hb.clean hb.tree hn copy
  have hu : members (n+1) u ∈ J ∩ (A R).edits G := pivot.symm ▸ mem_singleton_self _
  have yes := ((A R).edited_test G hj hu).1
  rw [eq,ite_eq_right (by simp)]
  exact edited_spec hi h.size hc hx hq ha yes hb.read hb.clean hb.tree hu copy

end
end Reservations.Paper.Basis.ScanPrice.Desk
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.answer_spec
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.edited_spec
