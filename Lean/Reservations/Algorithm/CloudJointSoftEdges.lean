import CloudJointSoftCards
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Keeping exactly the unpaid and charged successor labels

A release deletes each edge to a selected site's successor. At an
edited block we also remove every edge incident to the center.
The retained list uses the order of the original block. -/
namespace Reservations.Paper.Basis.ScanPrice.Desk
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region.Schedule SmallCut Flex Flex.Measure Cable Route MetricTSP
open Paths.Graphic Paths.Search Exposure Residual
set_option maxHeartbeats 2150000
set_option maxRecDepth 9700

def spent (n : ℕ) (L : List Ribbon.Item) (r : Row) :=
  Ribbon.adjacent n (L.map fun a => (a.1,a.2.2)) r.1.1

def residual (n : ℕ) (T : List Row) (L : List Ribbon.Item) :=
  T.filter fun r => !(spent n L r)

def off (n : ℕ) (u : Cell) (r : Row) :=
  !(equalCity n u r.1.1.1 || equalCity n u r.1.1.2)

def pairTest (n : ℕ) (a : Arc) (r : Row) := Ribbon.adjacent n [a] r.1.1

def findLabel (n : ℕ) (T : List Row) (a : Arc) :=
  ((T.filter (pairTest n a)).map fun r => r.1.2).getD 0 (0,0)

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

theorem portion (ht : Sections.Plan P J T) :
    Cash.Partial P (q.portion P.tree J) T := ⟨inter_subset_left,ht⟩

theorem spent_iff (release : b.Release) (pr : Ribbon.Printed b L) (hr : RowFor P e r) :
    spent n L r = true ↔ e ∈ b.selected.image release.take := by
  rw [spent,Ribbon.adjacent_iff,mem_image]
  constructor
  · rintro ⟨s,hs,eq⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
    refine ⟨_,pr.mem ha,Sym2.map.injective q.U_inj ?_⟩
    rw [(release.link _ (pr.mem ha)).2,←pr.after _ ha,Sections.row_map hr]
    exact (Sym2.eq_iff.mpr eq).symm
  rintro ⟨U,hu,rfl⟩
  obtain ⟨a,ha,rfl⟩ := pr.entry hu
  refine ⟨_,List.mem_map_of_mem ha,Sym2.eq_iff.mp ?_⟩
  rw [←Sections.row_map hr,(release.link _ hu).2,←pr.after _ ha]

theorem residual_spec (ht : Sections.Plan P J T)
    {a : q.HardChoice (q.portion P.tree J) J} (release : a.Release)
    (pr : Ribbon.Printed a L) :
    Cash.Partial P release.left (residual n T L) := by
  have h : q.portion P.tree J ∩ release.left = release.left := inter_eq_right.mpr release.kept
  rw [←h]
  refine (portion ht).filter _ (fun e he r hr => ?_)
  rw [Bool.not_eq_true',←Bool.not_eq_true,spent_iff release pr hr,
    HardChoice.Release.left,mem_sdiff,and_iff_right he]

theorem off_spec (ht : Cash.Partial P H T) (u : Cell) :
    Cash.Partial P (q.restEdges H (M u)) (T.filter (off n u)) := by
  have eq : H ∩ q.restEdges H (M u) = q.restEdges H (M u) :=
    inter_eq_right.mpr (filter_subset _ _)
  rw [←eq]
  refine ht.filter _ (fun e he r hr => ?_)
  simp only [off,Bool.not_eq_true',←Bool.not_eq_true,Bool.or_eq_true,equalCity_iff,
    q.rest_mem,and_iff_right he,Sections.row_map hr,Sym2.mem_iff]

theorem pairTest_iff (hr : RowFor P e r) (a : Arc) :
    pairTest n a r = true ↔ Sym2.map q.U e = s(M a.1,M a.2) := by
  rw [pairTest,Ribbon.adjacent_iff,Sections.row_map hr,Sym2.eq_iff]
  simp

theorem findLabel_spec (ht : Sections.Plan P J T) (he : e ∈ q.portion P.tree J)
    {a : Arc} (eq : Sym2.map q.U e = s(M a.1,M a.2)) :
    Names (P.labels e) (findLabel n T a) := by
  obtain ⟨r,hr,h⟩ := (portion ht).complete he
  let L := (T.filter (pairTest n a)).map fun r => r.1.2
  have mem : r.1.2 ∈ L := List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,(pairTest_iff h a).mpr eq⟩)
  have hit : findLabel n T a ∈ L := by
    change L.getD 0 (0,0) ∈ L
    generalize L = X at mem ⊢
    cases X with
    | nil => simp at mem
    | cons => simp [List.getD_eq_getElem?_getD]
  obtain ⟨w,hw,ew⟩ := List.mem_map.mp hit
  obtain ⟨hw,ok⟩ := List.mem_filter.mp hw
  obtain ⟨f,hf,valid⟩ := ht.sound hw
  have same : f = e := Sym2.map.injective q.U_inj (((pairTest_iff valid a).mp ok).trans eq.symm)
  rw [←same,←ew]
  exact Cash.named valid

end
end Reservations.Paper.Basis.ScanPrice.Desk
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.residual_spec
#print axioms Reservations.Paper.Basis.ScanPrice.Desk.findLabel_spec
