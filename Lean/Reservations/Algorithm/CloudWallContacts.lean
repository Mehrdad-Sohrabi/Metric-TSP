import CloudWallProgramInput
import CloudWallException
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Anchor cells, final components and band components on the same rows -/
namespace Reservations.Paper.Due
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff Flex Flex.Measure
open Cable Cable.OldRows SmallCut Manuscript.Sparse Manuscript.Sparse.Shore
set_option maxHeartbeats 2170000
set_option maxRecDepth 10900

abbrev Contacts := Pins.Contact × Pins.Contact

def contacts (p : Portfolio) (s : Sample) : Contacts :=
  let sheet := (s,(rowAt p s).1.2.2.2)
  (survey p.1.1 sheet s.2.1.1.1,survey p.1.1 sheet s.2.1.1.2)

def poles (u : Contacts) : Arc := (Pins.cities u.1,Pins.cities u.2)

def highPrefix (p : Portfolio) (s : Sample) := lower p.1.1 p.2.1 s s.1.2.1

def adjacent (p : Portfolio) (s : Sample) :=
  let f := highPrefix p s
  let n := p.1.1.1
  let a := poles (contacts p s)
  equalCity n (PathBoard.span n f a.1) (PathBoard.span n f a.2)

def thirdCell (p : Portfolio) (s : Sample) :=
  let u := contacts p s
  unusual (rowAt p s).1 (poles u) (u.1.2 ++ u.2.2)

def keptAll (p : Portfolio) (s : Sample) :=
  let u := contacts p s
  Pins.survived u.1 s.2.1.2.2 && Pins.survived u.2 s.2.1.2.2

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {i : Fin L.m}
  {s : Sample} {p : Portfolio} {U : Piece (n+1)} {u : Cell} {q : Pins.Contact}

theorem of_side (h : Side U u) : members (n+1) u = U := by
  ext x
  rw [mem_members,h x]

theorem contact_read (data : Pins.Raw L i U q) :
    reads (n+1) q.2 = L.finalContactsAt i U := by
  ext Z
  rw [reads_iff]
  constructor
  · rintro ⟨D,hD,rfl⟩
    obtain ⟨K,hK,side⟩ := data.classes.valid _ hD
    exact (of_side side).symm ▸ hK
  intro hZ
  obtain ⟨D,hD,side⟩ := data.classes.complete _ hZ
  exact ⟨D,hD,of_side side⟩

theorem copies_exists (E : Multiset (Label (n+1))) : ∃ r, Copies E r := by
  induction E using Multiset.induction_on with
  | empty => exact ⟨_,.nil⟩
  | cons e _ ih =>
    obtain ⟨r,h⟩ := ih
    induction e using Sym2.ind with
    | _ a b => exact ⟨_,.cons a b h⟩

theorem pole_eq (data : Pins.Raw L i U q) (mem : U ∈ (L.step i).ends)
    (far : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i U (anchorMass L i)) : members (n+1) (Pins.cities q) = X.A := by
  rw [Pins.cities,(Pins.winner_spec data mem far full X).key]
  exact of_side (unmask_spec X.A)

namespace Ready
variable (h : Ready W code p) (f : At W code i s)
include h f

theorem surveyData (mem : U ∈ (L.step i).ends) (side : Side U u) :
    Pins.Raw L i U (survey p.1.1 (s,(rowAt p s).1.2.2.2) u) := by
  obtain ⟨r,hr⟩ := copies_exists T.val
  let k : KitData := (p.1.1,r,book p.1.1 [] p.2.1)
  have ctx : TreeAt W code ∅ k := ⟨h.size,h.cost,h.value,hr,
    h.listing.book (fun _ => by simp) h.size h.cost⟩
  have sheet : SheetAt W code i (s,(rowAt p s).1.2.2.2) := ⟨f,(h.row f).site.final⟩
  exact survey_spec ctx sheet mem side

theorem leftData : Pins.Raw L i (L.U i) (contacts p s).1 :=
  h.surveyData f (mem_insert_self ..) f.left

theorem rightData : Pins.Raw L i (L.V i) (contacts p s).2 :=
  h.surveyData f (mem_insert_of_mem (mem_singleton_self _)) f.right

theorem keptAll_iff : keptAll p s = true ↔ Triangle.Stayed L i := by
  rw [keptAll,Bool.and_eq_true,
    Pins.survived_iff (h.leftData f) (mem_insert_self ..) f.centre (L.principal_disjoint_U i),
    Pins.survived_iff (h.rightData f) (mem_insert_of_mem (mem_singleton_self _)) f.centre
      (L.principal_disjoint_V i),Triangle.Stayed,Triangle.raw,union_subset_iff]

variable (far : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
include far full

theorem poleLeft : members (n+1) (poles (contacts p s)).1 = X.A :=
  pole_eq (h.leftData f) (mem_insert_self ..) far full X

theorem poleRight : members (n+1) (poles (contacts p s)).2 = Y.A :=
  pole_eq (h.rightData f) (mem_insert_of_mem (mem_singleton_self _)) far full Y

theorem adjacent_iff :
    adjacent p s = true ↔ part L (Route.top L i) X.A = part L (Route.top L i) Y.A := by
  have band := Route.top_band L i
  have labels : Records (L.lowPrefix (Route.top L i)) (highPrefix p s) :=
    h.listing.lower f h.size h.cost band f.price
  have first := side_of_members (h.poleLeft f far full X)
  have second := side_of_members (h.poleRight f far full Y)
  have left := ((L.site i).mem_children.mp
    ((L.localPlan _).final_sub (mem_filter.mp X.final).2)).1
  have right := ((L.site i).mem_children.mp
    ((L.localPlan _).final_sub (mem_filter.mp Y.final).2)).1
  simp only [adjacent,h.size,equalCity_iff,PathBoard.span_eq band labels left first,
    PathBoard.span_eq band labels right second]

theorem thirdCell_iff : thirdCell p s = true ↔ exception L i := by
  let X := chooseAnchor far full (i:=i) (U:=L.U i) (mem_insert_self ..)
  let Y := chooseAnchor far full (i:=i) (U:=L.V i) (mem_insert_of_mem (mem_singleton_self _))
  refine unusual_iff (h.row f).site far full X Y (h.poleLeft f far full X)
    (h.poleRight f far full Y) ?_
  rw [Triangle.contacts,← contact_read (h.leftData f),← contact_read (h.rightData f)]
  simp only [reads,List.map_append,List.toFinset_append]
end Ready
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Ready.adjacent_iff
#print axioms Reservations.Paper.Due.Ready.thirdCell_iff
#print axioms Reservations.Paper.Due.Ready.keptAll_iff
