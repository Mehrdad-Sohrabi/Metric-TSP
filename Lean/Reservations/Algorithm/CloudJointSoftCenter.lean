import CloudJointSoftPacket
import CloudBypassOptions
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The center reservation and the scalar charge at a fixed bypass -/
namespace Reservations.Paper.Basis.ScanPrice.Desk
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP
open Paths.Graphic Paths.Search Exposure Residual
set_option maxHeartbeats 2150000
set_option maxRecDepth 9700

def contacts (z : Tender) (u : Cell) :=
  z.1.1.2.filter fun v => Measure.adjacent z.1.1.1 (u,v)

def center (z : Tender) (T : List Row) (u v : Cell) : Cable.Source :=
  let n := z.1.1.1.1.1
  (findLabel n T (u,v),u,sale (lot z u (contacts z u)))

def bypass (z : Tender) (K : Cells) (T : List Row) (u : Cell)
    (w : Basis.Bypass.Choice) (L : List Ribbon.Item) :=
  let n := z.1.1.1.1.1
  let D := (residual n T L).filter (off n u)
  packet z D [w.2] (center z T u w.1.1.1 :: stubs z K T [u] L)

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

theorem contacts_eq (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n) :
    reads n (contacts z u) = q.neighbors (M u) := by
  have full : z.1.1.1 = ((n,z.1.1.1.1.2.1,z.1.1.1.1.2.2),z.1.1.1.2) :=
    Prod.ext (Prod.ext sz rfl) rfl
  ext V
  rw [contacts,full,reads_iff,Region.Schedule.neighbors,mem_filter,←h.final]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨hv,adj⟩ := List.mem_filter.mp hv
    exact ⟨reads_iff.mpr ⟨v,hv,rfl⟩,(h.status.adjacent_iff _).mp adj⟩
  rintro ⟨mem,adj⟩
  obtain ⟨v,hv,rfl⟩ := reads_iff.mp mem
  exact ⟨v,List.mem_filter.mpr ⟨hv,(h.status.adjacent_iff _).mpr adj⟩,rfl⟩

theorem center_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hj : J ∈ q.blocks.blocks) (ht : Sections.Plan P J T) {v : Cell}
    (hu : M u ∈ J) (hv : M v ∈ J) (adj : R.graph.Adj (M u) (M v))
    (he : e ∈ q.portion P.tree J) (eq : Sym2.map q.U e = s(M u,M v)) :
    Basis.Card (Region.Schedule.Bypass.rule q (M u) (P.labels e)) (center z T u v) := by
  have sub := q.blocks.sub _ hj
  have hit : M v ∈ q.neighbors (M u) := mem_filter.mpr ⟨sub hv,adj⟩
  have ne : (Region.Schedule.offers (M u) (q.neighbors (M u))).Nonempty :=
    ⟨_,mem_offers.mpr ⟨M v,hit,(P.atTree hj).label_pair he eq⟩⟩
  have ok := market sz (sub hu) (contacts_eq h sz) Subset.rfl ne
  rw [center,sz]
  exact ⟨findLabel_spec ht he (a:=(u,v)) eq,fun i => mem_members.symm,ok.menu⟩

theorem bypass_spec (h : Info S z.1 z.2 σ) (sz : z.1.1.1.1.1 = n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hk : reads n K = J) (ht : Sections.Plan P J T) (hu : M u ∈ J ∩ A.edits G)
    {w : Basis.Bypass.Choice}
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J (M u) (M w.1.1.1) (M w.1.1.2))
    {y : q.EditJump (q.portion P.tree J) J (M u)}
    (nm : Names y.jump.link w.2) (m : SoftEdit y G (M w.1.1.1) (M w.1.1.2))
    (pr : Ribbon.Printed m.b L) :
    ∃ D : P.Decision A G J, Retail.Filed (Alternative.ofDecision D) (bypass z K T u w L) ∧
      D.ends ≤ y.oddEnds G ∧
      R.price*(1-(Column.theta:ℝ)-Column.rho) + P.softScore m.r {M u} ≤ D.earned := by
  have hb := (mem_filter.mp hj).1
  let tree := P.atTree hb
  obtain ⟨_,ho,odd,_⟩ := A.edited_test G hb hu
  obtain ⟨b,hb',eb⟩ := OnTree.realizes (a.matched tree.connect)
  obtain ⟨i,he,ea⟩ := OnTree.realizes (a.flip.matched tree.connect)
  let D := P.softChoice A G hb hu m (m.valid hx hj tree a ho odd he ea)
  refine ⟨D,?_,D.edited hb y ?_,?_⟩
  · have st := cards (F:=[u]) h sz hb hk ht m.r pr
      (by simpa [reads] using fun V hv => m.after_ne hx tree a odd hv)
    rw [show reads n [u] = {M u} by simp [reads]] at st
    have head := center_spec h sz hb ht a.inside (mem_erase.mp a.flip.right.1).2 a.flip.right.2 he ea
    have one : Copies {y.jump.link} [w.2] := .add nm .nil
    have left := off_spec (residual_spec ht m.r pr) u
    rw [bypass,sz]
    exact packet_spec h sz left one (.cons head st) rfl rfl
  · intro j h' hn
    exact ite_eq_left ((mem_insert.mp h').resolve_right (fun hh => hn (mem_inter.mp hh).2))
  have hk' : D.pay ⊆ m.r.left :=
    fun _ h' => (q.rest_mem.mp (mem_sdiff.mp h').1).1
  have hg : R.price*(1-(Column.theta:ℝ)-Column.rho) + m.r.score {M u} P.labels ≤
      P.credit J D.kit := by
    refine le_sub_iff_add_le'.mpr ?_
    rw [← add_assoc]
    exact m.credit hc hx tree a ho odd he hb' ea eb
  rw [softScore,← add_assoc]
  exact le_trans (add_le_add hg le_rfl) (D.successor m.r hk')

end
end Reservations.Paper.Basis.ScanPrice.Desk
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.bypass_spec
