import Reservations.SiteRootPayments
import Reservations.CloudRestoreIntegral
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # One constant cap per removed root-free tail

The cap of each such tail is the smaller of its total stock estimate
and its principal-component bound. Use the standard variable cap when
its integral is already smaller. -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadT1
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (C : ChildTrees d) (L : d.Schedules hx) (root : Fin n)

def principalExcess (i : Fin L.m) (U : Piece n) :=
  max 0 (cutSum x U - pairSum x U ((L.step i).C.biUnion id) - 1)

def capAtSite (i : Fin L.m) (U : Piece n) :=
  min (principalExcess L i U) (inbound C U)

theorem cap_nonneg (i : Fin L.m) (U : Piece n) : 0 ≤ capAtSite C L i U :=
  le_min (le_max_left _ _) (inbound_nn C hx U)

def capFor (U : Piece n) : Option ℝ :=
  if h : ∃ i, U ∈ (L.step i).ends then
    if root ∉ U ∧ capAtSite C L h.choose U ≤ restore (Grid.excess x U)
    then some (capAtSite C L h.choose U) else none
  else none

def discounts (S : Finset (Cities n)) : Option ℝ :=
  if h : ∃ U : Piece n, Family.lift U = S then capFor C L root h.choose else none

theorem discounts_lift (U : Piece n) :
    discounts C L root (Family.lift U) = capFor C L root U := by
  have h : ∃ V : Piece n, Family.lift V = Family.lift U := ⟨U,rfl⟩
  rw [discounts,dite_eq_left h,lift_inj h.choose_spec]

theorem discounts_nn (S : Finset (Cities n)) (a : ℝ)
    (h : discounts C L root S = some a) : 0 ≤ a := by
  unfold discounts at h
  split at h
  · unfold capFor at h
    split_ifs at h with e _
    · exact (Option.some.inj h) ▸ cap_nonneg C L e.choose _
  contradiction

def paidTail (U : Piece n) :=
  (capFor C L root U).getD (restore (Grid.excess x U))

theorem paidTail_nn (U : Piece n) : 0 ≤ paidTail C L root U := by
  unfold paidTail
  cases h : capFor C L root U with
  | none => exact restore_nn _
  | some a => exact discounts_nn C L root (Family.lift U) a ((discounts_lift C L root U).trans h)

theorem paidTail_keep {U : Piece n} (h : U ∉ L.removals) :
    paidTail C L root U = restore (Grid.excess x U) := by
  have none : ¬ ∃ i, U ∈ (L.step i).ends := by
    rintro ⟨i,hi⟩
    exact h (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)
  simp [paidTail,capFor,none]

theorem paidTail_removed (i : Fin L.m) {U : Piece n} (hu : U ∈ (L.step i).ends)
    (hr : root ∉ U) :
    paidTail C L root U = min (restore (Grid.excess x U)) (capAtSite C L i U) := by
  have h : ∃ i, U ∈ (L.step i).ends := ⟨i,hu⟩
  rw [paidTail,capFor,dite_eq_left h,L.no_repeat h.choose_spec hu]
  rcases le_total (capAtSite C L i U) (restore (Grid.excess x U)) with e|e
  · rw [ite_eq_left ⟨hr,e⟩,min_eq_right e]; rfl
  rw [min_eq_left e]
  split
  · rename_i he
    exact le_antisymm he.2 e
  rfl

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.paidTail_removed
