import CloudFlexXLow
import CloudFlexXBranch
import Reservations.SiteNoContacts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Which ordinary requests have positive size?

Low assigned sets, medium assignments, and small and large high
assignments give the complete test. In the medium range a positive
increment forces prior exposure strictly below the threshold, so the
available pool is strictly positive whenever an assignment exists.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 2100000
set_option maxRecDepth 8800

def availableFrom (g : Evaluation) (K : Cells) (U : Cell) :=
  sees K fun V => allowed g K (U,V)

def ordinarySign (g : Evaluation) (K : Cells) (U : Cell) :=
  if tall g then
    if equalCity g.1.1.1 U (greater g)
    then takesLarge g K && availableFrom g K (greater g)
    else equalCity g.1.1.1 U (lesser g) && availableFrom g K (lesser g)
  else if trialRate g < k0 then picks g K U
  else decide (trialRate g < fH) &&
    (equalCity g.1.1.1 U (lesser g) && availableFrom g K (lesser g))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {K : Cells}
    {rx : RationalData x} {p t l : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}

def MediumChoice (L : d.Schedules hx) (p : Fin L.m → ℝ) :=
  (∀ i, ¬ isMedium L i → p i = 0) ∧
    ∀ i, isMedium L i →
      (L.localPlan (L.site i)).mediumPool (L.step i) (smallerEnd L i) (p i)

theorem MediumChoice.directions (hp : MediumChoice L p) : MediumDirections L p := by
  refine ⟨hp.1,fun i hi => ?_⟩
  exact (L.localPlan _).mediumPool_direction hx (L.in_plan i)
    (smallerEnd_spec L i).1 (hp.2 i hi)

theorem medium_choice (L : d.Schedules hx) (full : ∀ R, (L.localPlan R).Full) :
    ∃ p, MediumChoice L p ∧ MediumBillOpen L (mediumTransfer L p) := by
  obtain ⟨p,h,z,m⟩ := medium_verified L full
  exact ⟨p,⟨z,m⟩,h⟩

local notation "𝕢" => L.localPlan (L.site i)
local notation "𝕤" => L.step i

theorem MediumChoice.pos (hp : MediumChoice L p) (hi : isMedium L i) :
    (∃ V, (𝕢).canAssign (𝕤) (smallerEnd L i) V) ↔ 0 < p i := by
  rcases hp.2 i hi with ⟨eq,neg⟩|⟨V,ha,eq,_⟩
  · simp [neg,eq]
  have ht := Incidence.positive_increase Incidence.paperPolicy.theta_nn Incidence.paperPolicy.theta_lt
    ((L.site i).load_nn hx (L.step i) V) ha.2.1
  have hz := (medium_multipliers hi.1 hi.2).2.1
  change p i = 1-(L.trial i).z-(𝕢).time V (𝕤).live at eq
  exact iff_of_true ⟨_,ha⟩ (by linarith only [hz,ht,eq])

namespace Snapshot
variable (h : Snapshot L i g)
include h

theorem available_iff (hk : reads (n+1) K = (𝕢).contributes) (U : Cell) :
    availableFrom g K U = true ↔ ∃ V, withLargeTarget L i (members (n+1) U) V := by
  simp only [availableFrom,sees_iff,h.allowed_iff hk]
  constructor
  · exact fun ⟨_,_,he⟩ => ⟨_,he⟩
  rintro ⟨V,hv⟩
  have hm : V ∈ reads (n+1) K := by
    rw [hk]
    unfold withLargeTarget at hv
    split at hv
    · exact (mem_filter.mp hv.1).1
    unfold assignmentTarget at hv
    split at hv
    · exact (mem_filter.mp (mem_filter.mp hv.2).1).1
    exact hv.1
  obtain ⟨W,hw,rfl⟩ := reads_iff.mp hm
  exact ⟨W,hw,hv⟩

theorem small_fires (hk : reads (n+1) K = (𝕢).contributes) (hi : highSingle L i) :
    availableFrom g K (lesser g) = true ↔
      ((𝕢).highAssigned (𝕤) (largerEnd L i)).Nonempty := by
  rw [h.available_iff hk,h.lesser_eq]
  simp only [withLargeTarget,assignmentTarget,hi,smaller_ne_larger L i,
    and_false,ite_false,ite_true,true_and]
  rfl

theorem high_small_sign (hk : reads (n+1) K = (𝕢).contributes)
    (hi : highSingle L i) (ht : HighDirections L t) :
    availableFrom g K (lesser g) = true ↔ 0 < t i := by
  rw [h.small_fires hk hi]
  rcases (ht i).1 hi with ⟨eq,he⟩|⟨V,hv,_,pos,_⟩
  · simp [eq,he]
  exact iff_of_true ⟨V,hv⟩ (star_pos.trans pos)

theorem high_large_sign (hk : reads (n+1) K = (𝕢).contributes)
    (hi : highSingle L i) (hl : CountDirections L rx l) :
    (takesLarge g K && availableFrom g K (greater g)) = true ↔ 0 < l i := by
  rw [Bool.and_eq_true,h.takesLarge_iff hk rx,h.available_iff hk,h.greater_eq]
  by_cases yes : countLarge L rx i
  · simp only [withLargeTarget,hi,yes,true_and,ite_true]
    rcases ((hl i).1 yes).1 with ⟨eq,he⟩|⟨V,hv,hr,_,pos,_⟩
    · rw [eq]
      refine iff_of_false ?_ (lt_irrefl _)
      rintro ⟨V,hv,hr⟩
      have bound : (𝕢).largeRise (𝕤) (largerEnd L i) V ≤
          (𝕢).largeTotal (𝕤) (largerEnd L i) :=
        single_le_sum (f := (𝕢).largeRise (𝕤) (largerEnd L i))
          (fun W _ => ((𝕢).high_split_nn hx _ _ W).1) hv
      exact (hr.trans_le bound).ne he.symm
    exact iff_of_true ⟨V,hv,hr⟩ pos
  simp [yes,(hl i).2 yes]

theorem medium_sign (hk : reads (n+1) K = (𝕢).contributes)
    (hi : ¬ highSingle L i) (hp : MediumChoice L p)
    (hz : (k0:ℝ) ≤ (L.trial i).z) :
    (decide (trialRate g < fH) && availableFrom g K (lesser g)) = true ↔ 0 < p i := by
  rw [Bool.and_eq_true,decide_eq_true_eq,← Rat.cast_lt (K:=ℝ),h.trialRate_eq,
    h.available_iff hk,h.lesser_eq]
  simp only [withLargeTarget,assignmentTarget,hi,false_and,ite_false]
  by_cases hf : (L.trial i).z < (fH:ℝ)
  · exact (and_iff_right hf).trans (hp.pos ⟨hz,hf⟩)
  simp [hf,hp.1 i (fun m => hf m.2)]

theorem ordinarySign_iff (hk : reads (n+1) K = (𝕢).contributes) (rule : FirstOwner L)
    (hp : MediumChoice L p) (hq : LowDirections L rx q)
    (ht : HighDirections L t) (hl : CountDirections L rx l)
    {U : Cell} (hu : members (n+1) U ∈ (L.step i).ends) :
    ordinarySign g K U = true ↔ 0 < withLargePool L p q t l i (members (n+1) U) := by
  have small : equalCity g.1.1.1 U (lesser g) = true ↔ members (n+1) U = smallerEnd L i := by
    rw [h.size,equalCity_iff,h.lesser_eq]
  have large : equalCity g.1.1.1 U (greater g) = true ↔ members (n+1) U = largerEnd L i := by
    rw [h.size,equalCity_iff,h.greater_eq]
  have low : trialRate g < k0 ↔ (L.trial i).z < (k0:ℝ) := by
    rw [← Rat.cast_lt (K:=ℝ),h.trialRate_eq]
  by_cases hi : highSingle L i
  · simp only [ordinarySign,withLargePool,allContactPool,h.tall_iff,hi,large,ite_true,true_and]
    by_cases hg : members (n+1) U = largerEnd L i
    · rw [ite_eq_left hg,ite_eq_left hg,h.high_large_sign hk hi hl]
    rw [ite_eq_right hg,ite_eq_right hg,Bool.and_eq_true,small,h.high_small_sign hk hi ht]
    split <;> simp [*]
  simp only [ordinarySign,withLargePool,allContactPool,contactPool,h.tall_iff,hi,false_and,
    ite_false,low]
  by_cases hz : (L.trial i).z < (k0:ℝ)
  · rw [ite_eq_left hz,ite_eq_left hz,h.low_sign hk rule hz hq hu]
  rw [ite_eq_right hz,ite_eq_right hz,Bool.and_eq_true,Bool.and_eq_true,small]
  have m := h.medium_sign hk hi hp (not_lt.mp hz)
  rw [Bool.and_eq_true,decide_eq_true_eq] at m
  split <;> simp [*]

end Snapshot
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.ordinarySign_iff

