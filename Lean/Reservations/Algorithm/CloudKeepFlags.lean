import CloudKeepIncome
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # All source and recipient marks from the removal sites

An arbitrary list of sites suffices, including duplicate rows.
Uniqueness of the removed site's owner ensures agreement of all
occurrences, so there is no need to sort or deduplicate the marks.
-/
noncomputable section
namespace Reservations.Paper.Flex.Sign
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule
open SmallCut
open scoped Classical
set_option maxHeartbeats 950000
set_option maxRecDepth 7400

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {rx : RationalData x} {Z : SiteRequests L} {i : Fin L.m}
  {a : Site} {A : List Site} {P : Cells}

structure ListsSites (rx : RationalData x) (Z : SiteRequests L) (A : List Site) : Prop where
  sound : ∀ a ∈ A, ∃ i, Describes rx Z i a
  complete : ∀ i, ∃ a ∈ A, Describes rx Z i a


theorem Describes.list_iff (h : Describes rx Z i a)
    (u v : Bool) (D : Piece (n+1)) :
    (∃ E ∈ choose a u v, members (n+1) E = D) ↔
      (u = true ∧ L.U i = D) ∨ (v = true ∧ L.V i = D) := by
  cases u <;> cases v <;> simp [choose,h.left.member,h.right.member]

theorem ListsSites.all_iff (h : ListsSites rx Z A)
    (f : Site → Bool → Bool) (p : Piece (n+1) → Prop)
    (ok : ∀ {i a}, Describes rx Z i a → ∀ b, f a b = true ↔ p (corner L i b))
    {D : Piece (n+1)} (hD : D ∈ L.removals) :
    (∃ E ∈ A.flatMap (fun a => choose a (f a false) (f a true)), members (n+1) E = D) ↔
      p D := by
  constructor
  · rintro ⟨E,hE,eq⟩
    obtain ⟨a,u,v⟩ := List.mem_flatMap.mp hE
    obtain ⟨i,ha⟩ := h.sound _ u
    rcases (ha.list_iff _ _ _).mp ⟨E,v,eq⟩ with ⟨on,rfl⟩ | ⟨on,rfl⟩
    · exact (ok ha false).mp on
    exact (ok ha true).mp on
  intro x
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hD
  obtain ⟨a,u,v⟩ := h.complete i
  have target : (f a false = true ∧ L.U i = D) ∨ (f a true = true ∧ L.V i = D) := by
    rcases mem_insert.mp hi with rfl|eq
    · exact Or.inl ⟨(ok v false).mpr x,rfl⟩
    obtain rfl := mem_singleton.mp eq
    exact Or.inr ⟨(ok v true).mpr x,rfl⟩
  obtain ⟨E,hE,e⟩ := (v.list_iff _ _ _).mpr target
  exact ⟨E,List.mem_flatMap.mpr ⟨a,u,hE⟩,e⟩

theorem ListsSites.marked (h : ListsSites rx Z A)
    (hp : ∀ D, (∃ E ∈ P, members (n+1) E = D) ↔ D ∈ L.removals) :
    Marked L (extraEnabled L ((Cheap.plan L rx).en rx))
      (Z.extraAt ((Cheap.plan L rx).pair rx) (Cheap.plan L rx).inc) (P,flags n A) := by
  refine ⟨hp,fun D hD => h.all_iff enabled _ ?_ hD,
    fun D hD => h.all_iff (positive n) (fun U =>
      0 < Z.extraAt ((Cheap.plan L rx).pair rx) (Cheap.plan L rx).inc U) ?_ hD⟩
  · intro i a ha b
    rw [extra_enabled _ i (corner_mem L i b)]
    exact ha.enabled_iff b
  intro i a ha b
  rw [extraAt_eq _ _ _ i (corner_mem L i b)]
  exact ha.positive_iff b

end Reservations.Paper.Flex.Sign
#print axioms Reservations.Paper.Flex.Sign.ListsSites.marked
