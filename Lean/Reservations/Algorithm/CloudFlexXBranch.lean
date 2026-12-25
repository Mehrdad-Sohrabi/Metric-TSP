import CloudFlexXNarrow
import CloudFlexTicket
import CloudKeepLocal
import Reservations.SiteCountCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Detecting the second branch and the large-end count comparison -/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 2100000
set_option maxRecDepth 8900

def branched (g : Evaluation) (K : Cells) :=
  sees K fun U => highTarget g K U && !(listedIn g.1.1.1 g.2.1.2.2 U)

def early (g : Evaluation) :=
  tall g && (decide (trialRate g ≤ 0.260) && narrow g.1 g.2.1)

def upperTest (g : Evaluation) :=
  tall g && (decide (trialRate g ≤ 0.5) && opened g)

def takesLarge (g : Evaluation) (K : Cells) :=
  let near := decide (difference g ≤ trialRate g)
  let first := equalCity g.1.1.1 (greater g) g.2.1.1.1
  !(branched g K) && ((upperTest g && near) || (early g && (near || first)))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {K : Cells}
local notation "𝕢" => L.localPlan (L.site i)

namespace Snapshot
variable (h : Snapshot L i g)
include h

theorem narrow_iff : narrow g.1 g.2.1 = true ↔ ¬ 2 ≤ (L.step i).increase (L.site i) := by
  have v : g.1 = (((n+1),g.1.1.2),g.1.2) := by rw [← h.size]
  rw [v,h.ctx.narrow_iff (L.avail i) h.atStep]

theorem branched_eq (hk : reads (n+1) K = (𝕢).contributes) :
    branched g K = highSecond L i := by
  apply Bool.eq_iff_iff.mpr
  simp only [branched,sees_iff,Bool.and_eq_true,h.highTarget_iff hk,Bool.not_eq_true',
    ← Bool.not_eq_true,h.inside_iff,highSecond,Region.Schedule.branchTwo,decide_eq_true_eq]
  constructor
  · rintro ⟨U,_,hu,hn⟩ hs
    exact hn (hs hu)
  intro neg
  obtain ⟨B,hb,hn⟩ := Finset.not_subset.mp neg
  have hm : B ∈ reads (n+1) K := hk.symm ▸ (mem_filter.mp hb).1
  obtain ⟨U,hu,rfl⟩ := reads_iff.mp hm
  exact ⟨U,hu,hb,hn⟩

theorem early_iff :
    early g = true ↔ highSingle L i ∧ (L.trial i).z ≤ 0.260 ∧
      ¬ 2 ≤ (L.step i).increase (L.site i) := by
  rw [early,Bool.and_eq_true,h.tall_iff,Bool.and_eq_true,h.narrow_iff,
    decide_eq_true_eq,← Rat.cast_le (K:=ℝ),h.trialRate_eq]
  norm_num

theorem upperTest_iff (rx : RationalData x) :
    upperTest g = true ↔ highSingle L i ∧ highLower L rx i = true ∧
      openPrimary L i := by
  have eq : trialRate g = exactRate L rx i := Rat.cast_injective (α:=ℝ)
    (h.trialRate_eq.trans (exactRate_cast L rx i).symm)
  rw [upperTest,Bool.and_eq_true,h.tall_iff,Bool.and_eq_true,eq,h.opened_iff,highLower]

theorem near_iff : difference g ≤ trialRate g ↔ mateDifference x (L.step i) ≤ (L.trial i).z := by
  rw [← Rat.cast_le (K:=ℝ),h.difference_eq,h.trialRate_eq]

theorem takesLarge_iff (hk : reads (n+1) K = (𝕢).contributes) (rx : RationalData x) :
    takesLarge g K = true ↔ countLarge L rx i := by
  simp only [takesLarge,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',h.branched_eq hk,
    h.upperTest_iff rx,h.early_iff,decide_eq_true_eq,h.near_iff,h.size,equalCity_iff,
    h.greater_eq,h.atStep.first,countLarge,usesLarge,countFirst,openPrimary]
  constructor
  · rintro ⟨hs,⟨⟨hh,hz,hp,ho⟩,hn⟩|⟨⟨hh,hz,hc⟩,hv⟩⟩
    · exact .inl ⟨hh,hz,hs,hp,ho,hn⟩
    exact .inr ⟨⟨hh,hz,hs,hc⟩,hv⟩
  rintro (⟨hh,hz,hs,hp,ho,hn⟩|⟨⟨hh,hz,hs,hc⟩,hv⟩)
  · exact ⟨hs,.inl ⟨⟨hh,hz,hp,ho⟩,hn⟩⟩
  exact ⟨hs,.inr ⟨⟨hh,hz,hc⟩,hv⟩⟩

end Snapshot
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.takesLarge_iff

