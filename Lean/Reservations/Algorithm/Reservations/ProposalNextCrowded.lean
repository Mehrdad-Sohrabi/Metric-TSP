import Reservations.ProposalTodayMiddleActual
import Reservations.ProposalNextHighSupport
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Testing all three-pole cells before charging a split

Two easy ways of paying for three poles use, respectively, the total
mass of rows meeting two specified poles and the total mass of rows
meeting any two of the three. The tests here use the actual post-drop
matrix, without any hypothesis about the order of tree splits.
-/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset Column HeadPole
open scoped Classical
set_option maxHeartbeats 2700000
set_option maxRecDepth 6900
variable {I V : Type*} (D : Cell I V)

def hitsBoth (v u : V) (i : I) := 0 < D.share i v ∧ 0 < D.share i u

def hitsTwo (v u w : V) (i : I) :=
  D.hitsBoth v u i ∨ D.hitsBoth v w i ∨ D.hitsBoth u w i

def hitMass (p : I → Prop) := ∑ i ∈ D.live, if p i then D.mass i else 0

theorem hitMass_nn (p : I → Prop) : 0 ≤ D.hitMass p :=
  sum_nonneg fun _ hi => ite_nonneg (D.mass_nn hi) le_rfl

private theorem shares_three {a b c r m : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c)
    (hM : a + (b + c) ≤ m) (ha' : a ≤ r) (hb' : b ≤ r) (hc' : c ≤ r) :
    a + (b+c) - r ≤ c + (if 0 < a ∧ 0 < b then m else 0)/2 ∧
    a + (b+c) - r ≤ 2/3 * (if (0 < a ∧ 0 < b) ∨ (0 < a ∧ 0 < c) ∨ (0 < b ∧ 0 < c)
      then m else 0) := by
  constructor <;> split_ifs <;> grind

variable {v u w : V}

theorem three_hit_bounds (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w)
    (hv : v ∈ D.rem) (hu : u ∈ D.rem) (hw : w ∈ D.rem) :
    D.loss ≤ D.b w + D.hitMass (D.hitsBoth v u)/2 + ∑ a ∈ D.rem \ {v,u,w}, D.b a ∧
    D.loss ≤ 2/3 * D.hitMass (D.hitsTwo v u w) + ∑ a ∈ D.rem \ {v,u,w}, D.b a := by
  have ht : ({v,u,w} : Finset V) ⊆ D.rem := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hv,hu,hw⟩
  have hn : v ∉ ({u,w} : Finset V) := by simp [hvu,hvw]
  have hn' : u ∉ ({w} : Finset V) := by simp [huw]
  have loss := D.away ht
  simp only [sum_insert hn,sum_insert hn',sum_singleton] at loss
  have row (i) (hi : i ∈ D.live) := shares_three
    (D.nonneg i hi v hv) (D.nonneg i hi u hu) (D.nonneg i hi w hw)
    (m := D.mass i) (by
      have H := (sum_le_sum_of_subset_of_nonneg (f := D.share i) ht
        (fun _ hj _ => D.nonneg i hi _ hj)).trans (D.row i hi)
      rwa [sum_insert hn,sum_insert hn',sum_singleton] at H)
    (D.keep i hi v hv) (D.keep i hi u hu) (D.keep i hi w hw)
  constructor
  · refine loss.trans (add_le_add ?_ le_rfl)
    have hl := sum_le_sum (s := D.live) fun i hi => (row i hi).1
    rw [sum_add_distrib,← sum_div] at hl
    refine hl.trans (add_le_add (D.col w hw) ?_)
    rw [hitMass]
    exact le_of_eq (by congr 1; exact sum_congr rfl fun i _ => by rw [hitsBoth]; split_ifs <;> rfl)
  refine loss.trans (add_le_add ?_ le_rfl)
  rw [hitMass,mul_sum]
  refine sum_le_sum fun i hi => ?_
  refine (row i hi).2.trans_eq ?_
  rw [hitsTwo,hitsBoth,hitsBoth,hitsBoth]
  split_ifs <;> rfl

theorem three_debit (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w)
    (hl : D.large = {v,u,w}) :
    D.debit = (∑ z ∈ D.rem \ {v,u,w}, D.b z) + (D.topDef v + (D.topDef u + D.topDef w)) := by
  have hv : v ∈ D.large := by simp [hl]
  have hu : u ∈ D.large := by simp [hl]
  have hw : w ∈ D.large := by simp [hl]
  have ht : ({v,u,w} : Finset V) ⊆ D.rem := hl ▸ D.large_sub
  rw [debit,← sum_sdiff ht,sum_insert (show v ∉ ({u,w} : Finset V) by simp [hvu,hvw]),
    sum_insert (show u ∉ ({w} : Finset V) by simp [huw]),sum_singleton,
    D.fee_large hv,D.fee_large hu,D.fee_large hw]
  exact congrArg (· + (D.topDef v + (D.topDef u + D.topDef w))) (sum_congr rfl fun z hz =>
    D.fee_small (mem_sdiff.mp hz).1 (by rw [hl]; exact (mem_sdiff.mp hz).2))

theorem target_two_caps {S : Finset V} (hs : S ⊆ D.rem) (hh : ∑ v ∈ S, D.b v ≤ 1.005) :
    (∑ v ∈ S, targetPrice (D.b v)) ≤ 2*0.167*0.37 := by
  by_cases h : ∃ v ∈ S, 0.335 < D.b v
  · obtain ⟨v,hv,hp⟩ := h
    have hsub : S.erase v ⊆ D.rem := (erase_subset _ _).trans hs
    rw [← add_sum_erase _ _ hv] at hh ⊢
    linarith only [target_cap (D.b v),D.target_tiny hsub (by linarith only [hh,hp])]
  have hg : ∀ v ∈ S, D.b v ≤ 0.335 :=
    fun v hv => le_of_not_gt fun hh => h ⟨v,hv,hh⟩
  rw [sum_eq_zero (fun v hv => show targetPrice (D.b v) = 0 by
    rw [targetPrice,ite_eq_right (fun h => (hg v hv).not_gt h.1),
      ite_eq_right (fun h => by linarith only [hg v hv,h.1])])]
  norm_num

end Reservations.Laminar.HeadTripod.Cell
#print axioms Reservations.Laminar.HeadTripod.Cell.three_hit_bounds
#print axioms Reservations.Laminar.HeadTripod.Cell.three_debit
#print axioms Reservations.Laminar.HeadTripod.Cell.target_two_caps
