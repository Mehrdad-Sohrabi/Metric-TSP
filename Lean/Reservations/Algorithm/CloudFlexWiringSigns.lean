import CloudFlexWiringIndex
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Sign flags from the same dispatch used for attachment -/
noncomputable section
namespace Reservations.Paper.Attach
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open MetricTSP Assembly.Cheap SmallCut Flex Flex.Measure
set_option maxHeartbeats 2300000
set_option maxRecDepth 9200

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {i : Fin L.m} {Z : SiteRequests L} {A : ExtraAttachments L}
  {a : Fin L.m → ℝ} {S : Fin L.m → Measure.Entry}

namespace SiteRates

theorem sign_iff (h : SiteRates Z a A S) {I : List (Fin L.m)} (hi : ∀ i, i ∈ I)
    {H : Z.Selection} (ha : A.Valid H) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    (∃ E ∈ poolList (I.map S), members (n+1) E = U) ↔ 0 < Z.pool i U := by
  rw [poolList,h.dispatch_eq I]
  constructor
  · rintro ⟨E,hm,rfl'⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hm,hb⟩ := List.mem_filter.mp hb
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    rcases j with ((⟨k,⟨_|V,hp⟩⟩|j)|j)|j <;> try simp [menu] at hb
    have hv : V ∈ (L.step k).ends := hp.1
    have hs := (h.source hv).1
    have he : V = U := hs.symm.trans rfl'
    subst V
    rw [← L.no_repeat hv hu]
    exact hp.2
  intro hp
  let j : Request Z a A := .inl (.inl (.inl ⟨i,⟨some U,hu,hp⟩⟩))
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨j,rows_full hi ha _,rfl⟩,rfl⟩,rfl⟩,(h.source hu).1⟩
end SiteRates
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.SiteRates.sign_iff
