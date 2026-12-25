import CloudFlexChoiceTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# One ordered proposal list

Each regional candidate stores its uncovered share and its three sides.
Choose a maximizer, without testing for a positive final claim. Compute
the parent only after all successful rows have been collected. Every
comparison of cells is on the cities of the input graph.
-/
namespace Reservations.Paper.Proposals
open Flex SmallCut Finset
set_option maxHeartbeats 700000

abbrev Ticket := ℚ × Cell × Cell × Cell
abbrev Row := (ℚ × Cell) × List Ticket
abbrev Offer := (ℚ × Cell) × Ticket
abbrev Scored := ℚ × Cell × Cell × Cell × Cell × Cell

def maxima (L : List Ticket) :=
  L.filter fun x => (L.filter fun y => decide (x.1 < y.1)).isEmpty

def best (L : List Ticket) : Ticket := (maxima L).headD (0,[],[],[])

def collect (L : List Row) : List Offer :=
  (L.filter fun r => !r.2.isEmpty).map fun r => (r.1,best r.2)

def overlaps (n : ℕ) (U V : Cell) :=
  !((List.range n).filter fun i => U.contains i && V.contains i).isEmpty

def above (n : ℕ) (a : Offer) (D : Cell) :=
  contained n a.1.2 D && (!(contained n D a.1.2) && overlaps n D a.2.2.1)

def ancestors (n : ℕ) (A : List Offer) (a : Offer) : Cells :=
  List.range n :: ((A.map (fun b => b.1.2)).filter (above n a))

def innermost (n : ℕ) (K : Cells) :=
  K.filter fun D => (K.filter fun B => !(contained n D B)).isEmpty

def parent (n : ℕ) (A : List Offer) (a : Offer) :=
  (innermost n (ancestors n A a)).headD (List.range n)

def render (n : ℕ) (A : List Offer) (a : Offer) : Scored :=
  (a.1.1,a.1.2,a.2.2.1,parent n A a,a.2.2.2)

def listing (n : ℕ) (L : List Row) : List Scored :=
  let A := collect L
  A.map (render n A)

theorem maxima_iff (L : List Ticket) (t : Ticket) :
    t ∈ maxima L ↔ t ∈ L ∧ ∀ x ∈ L, x.1 ≤ t.1 := by
  simp only [maxima,List.mem_filter,List.isEmpty_iff,List.filter_eq_nil_iff,decide_eq_true_eq,not_lt]

theorem best_spec {L : List Ticket} (h : L ≠ []) :
    best L ∈ L ∧ ∀ x ∈ L, x.1 ≤ (best L).1 := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨t,ht,m⟩ := L.toFinset.exists_max_image Prod.fst ⟨u,List.mem_toFinset.mpr hu⟩
  have hit := (maxima_iff L t).mpr
    ⟨List.mem_toFinset.mp ht,fun q hq => m q (List.mem_toFinset.mpr hq)⟩
  apply (maxima_iff ..).mp
  unfold best
  cases e : maxima L with
  | nil => rw [e] at hit; exact (List.not_mem_nil hit).elim
  | cons a l => exact List.mem_cons_self ..

theorem overlaps_iff (n : ℕ) (U V : Cell) :
    overlaps n U V = true ↔ (members n U ∩ members n V).Nonempty := by
  simp only [overlaps,Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff,
    List.filter_eq_nil_iff,List.mem_range,Bool.and_eq_true,List.contains_iff_mem]
  push Not
  constructor
  · rintro ⟨i,hi,h₁,h₂⟩
    exact ⟨⟨i,hi⟩,mem_inter.mpr ⟨mem_members.mpr h₁,mem_members.mpr h₂⟩⟩
  rintro ⟨i,hi⟩
  exact ⟨i.val,i.isLt,mem_members.mp (mem_inter.mp hi).1,mem_members.mp (mem_inter.mp hi).2⟩

theorem above_iff (n : ℕ) (a : Offer) (D : Cell) :
    above n a D = true ↔ members n a.1.2 ⊂ members n D ∧
      (members n D ∩ members n a.2.2.1).Nonempty := by
  rw [above,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,contained_iff,contained_iff,
    overlaps_iff]
  exact and_assoc.symm

theorem innermost_iff (n : ℕ) (K : Cells) (D : Cell) :
    D ∈ innermost n K ↔ D ∈ K ∧ ∀ B ∈ K, members n D ⊆ members n B := by
  simp only [innermost,List.mem_filter,List.isEmpty_iff,List.filter_eq_nil_iff,
    Bool.not_eq_true',← Bool.not_eq_true,not_not,contained_iff]

theorem parent_eq (n : ℕ) (A : List Offer) (a : Offer) {P : Finset (Fin n)}
    (hit : ∃ D ∈ ancestors n A a, members n D = P)
    (small : ∀ B ∈ ancestors n A a, P ⊆ members n B) :
    members n (parent n A a) = P := by
  obtain ⟨D,hD,rfl⟩ := hit
  have inside := (innermost_iff n _ D).mpr ⟨hD,small⟩
  have h : parent n A a ∈ innermost n (ancestors n A a) := by
    unfold parent
    cases e : innermost n (ancestors n A a) with
    | nil => rw [e] at inside; exact (List.not_mem_nil inside).elim
    | cons a l => exact List.mem_cons_self ..
  obtain ⟨m,least⟩ := (innermost_iff ..).mp h
  exact Subset.antisymm (least D hD) (small _ m)

end Reservations.Paper.Proposals
#print axioms Reservations.Paper.Proposals.parent_eq
