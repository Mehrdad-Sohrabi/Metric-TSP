import Reservations.HeadComparable
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A split passing rule (i) also has both no-witness inequalities
of rule (iii). This uses the original-city test, including the
requirement that no disjoint original cell can cross either side. -/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Witness
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (ht : IsKruskal (-c) K₀)
  (root : Fin n) (K : Piece n → Prop) (P : d.Region) (a b : Fin P.children.card)
local notation "por" => portionAt (T:=T) C L hc ht
local notation "keep" => aboveKeep K P.P
local notation "M" => flexTotal hn C (por) root (keep) P.P P a b
local notation "m" => amount (T:=T) hn C L hc ht root (keep) P a b

theorem all_opposites : m P.Pᶜ = M := by
  rw [amount_original]
  unfold flexTotal
  refine sum_congr ?_ (fun _ _ => rfl)
  apply filter_true_of_mem
  intro i hi
  have act : i ∈ active (T:=T) hn C L hc ht root K P :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  have sep := active_opp (T:=T) hn C L hc ht root K P act
  exact fun _ h => mem_compl.mpr (disjoint_left.mp sep.symm h)

theorem stop_of_big (hr : root ∉ P.P)
    (big : cutSum (splitPoint x root) (Family.lift P.P) - 1 < M) :
    stop (T:=T) hn C L hc ht root (keep) P a b := by
  rw [cutSum_splitPoint_lift root P.P hr] at big
  refine ⟨by linarith only [big],?_⟩
  rintro ⟨I,test,short⟩
  obtain ⟨W,which,low⟩ := deficient_of_shortfall hx hr test.1 short
  have both := respects_both (T:=T) hn C L hc ht root K P
    (I:=I) ⟨test.1,fun U hu lt h => test.2.1 U hu lt
      ((aboveKeep_above P.upper.nonempty lt).mpr h),test.2.2⟩
  have whole : respects (T:=T) hn C L hc ht root K P W ∧ W ⊆ P.Pᶜ := by
    rcases which with rfl|rfl
    · exact ⟨both.1,fun _ h => mem_compl.mpr (disjoint_left.mp test.1.off h)⟩
    exact ⟨both.2,fun _ h => mem_compl.mpr fun bad => mem_compl.mp h (mem_union_left _ bad)⟩
  have off : Disjoint P.P P.Pᶜ :=
    disjoint_left.mpr fun _ h k => (mem_compl.mp k) h
  have delta := difference (T:=T) hn C L hc ht root K P a b off whole.1 whole.2
  rw [all_opposites (T:=T) hn C L hc ht root K P a b,← cutSum_eq_pairSum] at delta
  linarith only [big,delta,(lt_min_iff.mp low).2]

end Reservations.Laminar.HeadTripod.Witness
#print axioms Reservations.Laminar.HeadTripod.Witness.stop_of_big
