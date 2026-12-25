import CloudFlexXHigh
import Reservations.SiteFarthestOffer
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Activation of a far offer

Among admissible offers we require a positive one whenever one exists.
This normalization only increases the available amount. The machine
checks positivity by scanning the principal component for a linked
final cell.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Column Grid Bands
open SmallCut MetricTSP Assembly Bands.Region.Schedule
set_option maxHeartbeats 2000000
set_option maxRecDepth 8900

def wantsFar (g : Evaluation) (K : Cells) :=
  tall g && (!(branched g K) && (opened g && !(availableFrom g K (lesser g))))
def farLink (g : Evaluation) (U : Cell) :=
  listedIn g.1.1.1 g.2.1.2.2 U && decide (0 < link g.1 (lesser g,U))
def farSign (g : Evaluation) (K : Cells) :=
  wantsFar g K && sees g.2.2.2 (farLink g)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {i : Fin L.m} {g : Evaluation} {K : Cells}
    {a : Fin L.m → ℝ}

def FarChoice (L : d.Schedules hx) (a : Fin L.m → ℝ) :=
  FarDirections L a ∧ ∀ i, needsFar L i → (∃ b, 0 < b ∧ FarOffer L i b) → 0 < a i

theorem far_choice (L : d.Schedules hx) (full : ∀ R, (L.localPlan R).Full) :
    ∃ a, FarChoice L a := by
  obtain ⟨b,hb⟩ := far_directions L full
  have lift (i : Fin L.m) : ∃ r, b i ≤ r ∧
      (0 < r → needsFar L i ∧ FarOffer L i r) ∧
      (needsFar L i → (∃ u, 0 < u ∧ FarOffer L i u) → 0 < r) := by
    by_cases pos : 0 < b i
    · exact ⟨b i,le_rfl,(hb i).2.1,fun _ _ => pos⟩
    by_cases ok : needsFar L i ∧ ∃ u, 0 < u ∧ FarOffer L i u
    · obtain ⟨h,u,p,o⟩ := ok
      exact ⟨u,(not_lt.mp pos).trans p.le,fun _ => ⟨h,o⟩,fun _ _ => p⟩
    exact ⟨b i,le_rfl,(hb i).2.1,fun h j => (ok ⟨h,j⟩).elim⟩
  choose a good using lift
  refine ⟨a,fun i => ⟨(hb i).1.trans (good i).1,(good i).2.1,?_⟩,fun i => (good i).2.2⟩
  exact fun h t => ((hb i).2.2 h t).trans (add_le_add_right (good i).1 _)

local notation "𝕢" => L.localPlan (L.site i)
namespace Snapshot
variable (h : Snapshot L i g)
include h

theorem wantsFar_iff (hk : reads (n+1) K = (𝕢).contributes) :
    wantsFar g K = true ↔ needsFar L i := by
  simp only [wantsFar,Bool.and_eq_true,h.tall_iff,Bool.not_eq_true',
    h.branched_eq hk,h.opened_iff,needsFar]
  apply and_congr_right
  intro hi
  have no : availableFrom g K (lesser g) = false ↔ highCount L i = 0 := by
    rw [← Bool.not_eq_true,h.small_fires hk hi,not_nonempty_iff_eq_empty,
      highCount,Finset.card_eq_zero]
  rw [no,openPrimary,Bands.Schedules.Principal,and_assoc]

theorem positiveFar_iff :
    sees g.2.2.2 (farLink g) = true ↔ ∃ b, 0 < b ∧ FarOffer L i b := by
  simp only [sees_iff,farLink,Bool.and_eq_true,h.inside_iff,decide_eq_true_eq]
  have eq (U : Cell) : 0 < link g.1 (lesser g,U) ↔
      0 < (L.site i).link (smallerEnd L i) (members (n+1) U) := by
    rw [← Rat.cast_lt (K:=ℝ),Rat.cast_zero,h.arc_amount]
    simp only [h.lesser_eq]
  constructor
  · rintro ⟨U,hu,hc,hp⟩
    have hf : members (n+1) U ∈ (𝕢).final := by
      rw [← h.final,List.mem_toFinset,List.mem_map]
      exact ⟨U,hu,rfl⟩
    have hm := (eq U).mp hp
    have he : (L.site i).graph.Adj (smallerEnd L i) (members (n+1) U) :=
      Classical.byContradiction fun hn => hm.ne ((L.site i).link_zero hn).symm
    exact ⟨_,lt_min zero_lt_one hm,_,hc,hf,he,min_le_left ..,min_le_right ..⟩
  rintro ⟨b,hb,U,hc,hf,_,_,hl⟩
  rw [← h.final,List.mem_toFinset,List.mem_map] at hf
  obtain ⟨V,hv,rfl⟩ := hf
  exact ⟨V,hv,hc,(eq V).mpr (hb.trans_le hl)⟩

theorem farSign_iff (hk : reads (n+1) K = (𝕢).contributes) (ha : FarChoice L a) :
    farSign g K = true ↔ 0 < a i := by
  rw [farSign,Bool.and_eq_true,h.wantsFar_iff hk,h.positiveFar_iff]
  exact ⟨fun p => ha.2 i p.1 p.2,fun p =>
    ⟨((ha.1 i).2.1 p).1,a i,p,((ha.1 i).2.1 p).2⟩⟩
end Snapshot
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Snapshot.farSign_iff

