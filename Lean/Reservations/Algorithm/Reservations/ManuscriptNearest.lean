import Reservations.ManuscriptBridges

/-!
# Two outward directions in the descending bridge construction

A direction can be empty. Once the first bridge on each nonempty
side is specified, the tests and their reduction property are derived.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- Each farther slot is on the far side of a first bridge. -/
structure Outward (D : System I J A) (H : Set A) (j : J) (ds : Bool) where
  first : Bool → Option A
  test : ∀ t a, first t = some a → a ∈ D.opposite H j ds
  farther : ∀ d ∈ D.opposite H j ds, ∃ t b, first t = some b ∧
    (d = b ∨ ∃ C : D.BridgeCut j b, d ∈ C.far)

namespace Outward
variable {H : Set A} {j : J} {ds : Bool} (P : D.Outward H j ds)
def tests := ({true,false} : Finset Bool).biUnion (fun t => (P.first t).toFinset)

theorem mem {a : A} : a ∈ P.tests ↔ ∃ t, P.first t = some a := by
  simp only [tests,mem_biUnion,Option.mem_toFinset,Option.mem_def]
  exact ⟨fun ⟨t,_,h⟩ => ⟨t,h⟩,fun ⟨t,h⟩ => ⟨t,by cases t <;> simp,h⟩⟩

theorem two : P.tests.card ≤ 2 := by
  have h : P.tests ⊆ (P.first true).toFinset ∪ (P.first false).toFinset := by
    intro a ha
    obtain ⟨t,ht⟩ := P.mem.mp ha
    cases t
    · exact mem_union_right _ (by simp [ht])
    · exact mem_union_left _ (by simp [ht])
  apply (card_le_card h).trans
  apply (card_union_le ..).trans
  cases P.first true <;> cases P.first false <;> simp

theorem lower (a : A) (ha : a ∈ P.tests) : a ∈ D.opposite H j ds := by
  obtain ⟨t,ht⟩ := P.mem.mp ha
  exact P.test t a ht

theorem reduce (S : Finset I)
    (hs : ∀ i ∈ S, ∃ k c, D.ht k < D.ht j ∧ i = D.slot k c)
    (d : A) (hd : d ∈ D.opposite H j ds) (ha : D.mark j + d ∈ pins D.raw S) :
    D.mark j ∈ pins D.raw S ∨ ∃ c ∈ P.tests, D.mark j + c ∈ pins D.raw S := by
  obtain ⟨t,b,he,h⟩ := P.farther d hd
  have hb := P.mem.mpr ⟨t,he⟩
  rcases h with rfl|⟨C,hc⟩
  · exact .inr ⟨_,hb,ha⟩
  exact (C.reduce hs hc ha).imp_right (fun h => ⟨_,hb,h⟩)

theorem retained (hh : D.Distinct) (d : A) (hd : d ∈ D.opposite H j ds)
    (hr : ∀ b ∈ P.tests, ∀ C : D.BridgeCut j b, D.mark j + d ∈ C.near ∨ D.mark j + d ∈ C.far) :
    d ∈ P.tests := by
  obtain ⟨t,b,he,h⟩ := P.farther d hd
  have hb := P.mem.mpr ⟨t,he⟩
  by_cases e : d = b
  · exact e.symm ▸ hb
  obtain ⟨C,hc⟩ := h.resolve_left e
  obtain ⟨k,c,_,eq⟩ := (P.lower _ hb).1
  obtain ⟨l,r,_,ed⟩ := hd.1
  exact (C.forced hc (by rw [ed]; exact D.slot_neP _ _) e (hh.nz j)
    (by rw [eq];exact hh.sep j _ _) (hr _ hb C)).elim
end Outward
end Reservations.Selection.System
