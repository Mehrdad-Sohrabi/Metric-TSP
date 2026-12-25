import Reservations.ManuscriptDisjoint
import Reservations.ManuscriptFresh

/-!
# Classification of the forced pairs in §13
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Classical
set_option maxHeartbeats 1400000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}

namespace Doubled
variable (h : D.Doubled j)
theorem cross (hh : D.Distinct) (O : Finset A) (ht : O.card ≤ 2)
    (ho : ∀ c ∈ O, ∃ i e, D.ht i < D.ht j ∧ c = D.value i e)
    (hl : ¬ D.forcedW O j ⊆ h.firstPair) (hr : ¬ D.forcedW O j ⊆ h.otherPair) :
    D.forcedW O j = h.partners ∨
    D.forcedW O j = {D.value h.k h.b,D.value h.l h.c} ∨
    D.forcedW O j = {D.value h.i h.d,D.value h.l h.c} ∨
    D.forcedW O j = {D.value h.i (!h.d),D.value h.k h.b} := by
  obtain ⟨a,ha,na⟩ := Finset.not_subset.mp hr
  obtain ⟨b,hb,nb⟩ := Finset.not_subset.mp hl
  have left := (h.forced_in_pair hh ho ha).resolve_right na
  have right := (h.forced_in_pair hh ho hb).resolve_left nb
  have ne : a ≠ b := fun e => nb (e ▸ left)
  have eq : D.forcedW O j = {a,b} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    rw [card_pair ne,((h.pair_or_two hh ht ho).resolve_left hl).resolve_left hr]
  rw [eq]
  simp only [firstPair,otherPair,mem_insert,mem_singleton] at left right
  rcases left with rfl|rfl <;> rcases right with rfl|rfl
  · exact .inl rfl
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr (pair_comm _ _)))
  · exact .inr (.inl rfl)

omit [AddCommGroup A] [Module F A] in
private theorem diff {a b c d : A} (h₁ : a ≠ c) (h₂ : a ≠ d) :
    ({a,b} : Finset A) ≠ {c,d} := by
  intro e
  have ha : a ∈ ({c,d} : Finset A) := e ▸ mem_insert_self _ _
  simp [h₁,h₂] at ha

theorem extra_lower (hs : ¬D.Double h.i) :
    h.supplement {D.value h.k h.b,D.value h.l h.c} = some (h.i,h.d) := by
  have ne := fun e : h.k = h.i => h.lt.ne (congrArg D.ht e)
  have np : ({D.value h.k h.b,D.value h.l h.c} : Finset A) ≠ h.partners :=
    diff (D.value_ne_htP _ _ ne) (D.value_ne_htP _ _ ne)
  simp [supplement,np,hs]

theorem extra_right (hs : D.Double h.i) :
    h.supplement {D.value h.i h.d,D.value h.l h.c} = some (h.k,h.b) := by
  have ne := fun e : h.l = h.i => h.lt'.ne (congrArg D.ht e)
  have np : ({D.value h.i h.d,D.value h.l h.c} : Finset A) ≠ h.partners := by
    rw [pair_comm]
    exact diff (D.value_ne_htP _ _ ne) (D.value_ne_htP _ _ ne)
  simp [supplement,np,hs]

theorem extra_left (hs : D.Double h.i) :
    h.supplement {D.value h.i (!h.d),D.value h.k h.b} = some (h.l,h.c) := by
  have ne := fun e : h.k = h.i => h.lt.ne (congrArg D.ht e)
  have np : ({D.value h.i (!h.d),D.value h.k h.b} : Finset A) ≠ h.partners := by
    rw [pair_comm]
    exact diff (D.value_ne_htP _ _ ne) (D.value_ne_htP _ _ ne)
  have nr : ({D.value h.i (!h.d),D.value h.k h.b} : Finset A) ≠
      {D.value h.i h.d,D.value h.l h.c} := by
    rw [pair_comm]
    exact diff (D.value_ne_htP _ _ ne) (D.value_ne_htP _ _ h.ne)
  simp [supplement,np,hs,nr]

end Doubled
end Reservations.Selection.System
