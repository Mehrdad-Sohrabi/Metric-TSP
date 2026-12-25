import Reservations.ManuscriptCoins

/-!
# Witness selection for a doubly represented mark

Take a complete representation whenever it includes all forced witnesses.
For a remaining pair use the two exceptional rows of the witness table
in §13 and the image under interchange of the two representations.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Classical
set_option maxHeartbeats 2100000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J}

namespace Doubled
variable (h : D.Doubled j)

def firstPair := ({D.value h.i h.d,D.value h.k h.b} : Finset A)
def otherPair := ({D.value h.i (!h.d),D.value h.l h.c} : Finset A)
def partners := ({D.value h.i h.d,D.value h.i (!h.d)} : Finset A)

/-- The index of the optional witness and its orientation. -/
def supplement (S : Finset A) : Option (J × Bool) :=
  if S = h.partners then none
  else if S = {D.value h.k h.b,D.value h.l h.c} ∧ ¬D.Double h.i then some (h.i,h.d)
  else if S = {D.value h.i h.d,D.value h.l h.c} ∧ D.Double h.i then some (h.k,h.b)
  else if S = {D.value h.i (!h.d),D.value h.k h.b} ∧ D.Double h.i then some (h.l,h.c)
  else none

def witnesses (S : Finset A) (ω : TrialWords J) (ds : Bool) : Finset A :=
  if S ⊆ h.firstPair then h.firstPair
  else if S ⊆ h.otherPair then h.otherPair
  else match h.supplement S with
    | none => S
    | some (k,e) =>
        if TrialWords.includeExtra ω j ds then insert (D.value k e) S else S

theorem includes_forced (S : Finset A) (ω : TrialWords J) (ds : Bool) :
    S ⊆ h.witnesses S ω ds := by
  unfold witnesses
  split
  · assumption
  split
  · assumption
  split
  · exact Subset.rfl
  split
  · exact subset_insert ..
  exact Subset.rfl

theorem left_agree {a : A} (ha : a ∈ h.firstPair) :
    ∃ i, D.mark j + a = D.raw i := by
  simp only [firstPair,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨D.slot h.k h.b,sum_cancelP h.left⟩
  · exact ⟨D.slot h.i h.d,sum_cancelP (h.left.trans (add_comm _ _))⟩

theorem right_agree {a : A} (ha : a ∈ h.otherPair) :
    ∃ i, D.mark j + a = D.raw i := by
  simp only [otherPair,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ⟨D.slot h.l h.c,sum_cancelP h.right⟩
  · exact ⟨D.slot h.i (!h.d),sum_cancelP (h.right.trans (add_comm _ _))⟩

theorem forced_in_pair (hh : D.Distinct) {O : Finset A}
    (ho : ∀ c ∈ O, ∃ i e, D.ht i < D.ht j ∧ c = D.value i e)
    {a : A} (ha : a ∈ D.forcedW O j) : a ∈ h.firstPair ∨ a ∈ h.otherPair := by
  obtain ⟨⟨c,hc,he⟩,k,b,rfl⟩ := (D.mem_forcedW).mp ha
  obtain ⟨t,e,lt,rfl⟩ := ho _ hc
  have eq := D.double_slotsP hh h lt (sum_cancelP' he)
  simpa only [firstPair,otherPair,mem_insert,mem_singleton,or_assoc] using eq

theorem pair_or_two (hh : D.Distinct) {O : Finset A} (ht : O.card ≤ 2)
    (ho : ∀ c ∈ O, ∃ i e, D.ht i < D.ht j ∧ c = D.value i e) :
    (D.forcedW O j ⊆ h.firstPair) ∨ (D.forcedW O j ⊆ h.otherPair) ∨
      (D.forcedW O j).card = 2 := by
  have le : (D.forcedW O j).card ≤ 2 :=
    (card_filter_le ..).trans (card_image_le.trans ht)
  by_cases h2 : (D.forcedW O j).card = 2
  · exact .inr (.inr h2)
  rcases (D.forcedW O j).eq_empty_or_nonempty with he|hp
  · rw [he]; exact .inl (empty_subset _)
  obtain ⟨a,ha⟩ := hp
  have hs : D.forcedW O j ⊆ {a} := by
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr ha) (by rw [card_singleton];omega)).symm.subset
  rcases h.forced_in_pair hh ho ha with h1|h1
  · exact .inl (hs.trans (singleton_subset_iff.mpr h1))
  exact .inr (.inl (hs.trans (singleton_subset_iff.mpr h1)))

theorem optional_mem {S : Finset A} {k e} (ho : h.supplement S = some (k,e)) :
    D.ht k < D.ht j ∧ D.value k e ∈ h.firstPair ∪ h.otherPair := by
  unfold supplement at ho
  split at ho
  · contradiction
  split at ho
  · cases ho; exact ⟨h.top,mem_union_left _ (mem_insert_self ..)⟩
  split at ho
  · cases ho; exact ⟨h.lt.trans h.top,mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))⟩
  split at ho
  · cases ho; exact ⟨h.lt'.trans h.top,mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))⟩
  contradiction

end Doubled
end Reservations.Selection.System
