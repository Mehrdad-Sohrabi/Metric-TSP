import Reservations.SiteCountContact
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The unique additional component at a one-component increase (§12)

All outside neighbours of the removed pair have the same previous
component as C₀. If the increase is one, deleting C₀ makes the previous
component map injective. The outside contacts therefore lie together.
-/
noncomputable section
namespace Reservations.Bands.Region.Step
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
open Residual Exposure
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d} {s : Step n}
  {A B F G : Piece n}

theorem Available.previous_touch (h : s.Available R)
    (ha : A ∈ s.rest) (hb : B ∈ s.ends) (he : R.graph.Adj B A) :
    previous R s (cluster R.graph s.rest A) = previous R s s.C := by
  have hh : ∃ V ∈ s.C, R.graph.Adj B V := by
    rcases mem_insert.mp hb with rfl|hh
    · exact h.touchU
    rw [mem_singleton.mp hh]
    exact h.touchV
  obtain ⟨V,hv,hbv⟩ := hh
  have hl := s.rest_sub (h.C_sub hv)
  have hr : (remaining R.graph s.live).Adj B V := ⟨hbv,ends_sub h hb,hl⟩
  have ht : (remaining R.graph s.live).Adj A B := ⟨he.symm,s.rest_sub ha,ends_sub h hb⟩
  rw [cluster_at h.principal hv,previous_eq ha,previous_eq (h.C_sub hv)]
  exact cluster_eq (mem_cluster.mpr ⟨hl,ht.reachable.trans hr.reachable⟩)

theorem Available.outside_coincide (h : s.Available R) (h1 : s.increase R = 1)
    (ha : A ∈ s.rest) (hna : A ∉ s.C) (hb : B ∈ s.ends) (he : R.graph.Adj B A)
    (hf : F ∈ s.rest) (hnf : F ∉ s.C) (hg : G ∈ s.ends) (hek : R.graph.Adj G F) :
    cluster R.graph s.rest A = cluster R.graph s.rest F := by
  let S := clusters R.graph s.rest
  let f := previous R s
  have hc : s.C ∈ S := by
    obtain ⟨v,hv,_⟩ := h.touchU
    rw [cluster_at h.principal hv]
    exact mem_image_of_mem _ (h.C_sub hv)
  have hv {v} (hr : v ∈ s.rest) (hn : v ∉ s.C) : cluster R.graph s.rest v ∈ S.erase s.C :=
    mem_erase.mpr ⟨fun he => hn (he ▸ cluster_self R.graph hr),mem_image_of_mem _ hr⟩
  have ha' := hv ha hna
  have hf' := hv hf hnf
  have hea := h.previous_touch ha hb he
  have hef := h.previous_touch hf hg hek
  have hi : Set.InjOn f (S.erase s.C) := by
    apply card_image_iff.mp
    have huv : (S.erase s.C).image f = S.image f := by
      refine Subset.antisymm (image_mono f (erase_subset ..)) ?_
      intro K hK
      obtain ⟨J,hJ,rfl⟩ := mem_image.mp hK
      by_cases hh : J = s.C
      · exact mem_image.mpr ⟨_,ha',hh.symm ▸ hea⟩
      exact mem_image_of_mem _ (mem_erase.mpr ⟨hh,hJ⟩)
    rw [huv,card_erase_of_mem hc]
    unfold S f
    rw [h.previous_image,h.count,h1]
    omega
  exact hi ha' hf' (hea.trans hef.symm)

theorem Available.alternate_reach (h : s.Available R) (h1 : s.increase R = 1)
    (ha : A ∈ s.rest) (hna : A ∉ s.C) (he : R.graph.Adj s.U A)
    (hf : F ∈ s.rest) (hnf : F ∉ s.C) (hek : R.graph.Adj s.V F) :
    (remaining R.graph (s.live.erase s.U)).Reachable s.V A := by
  have hc := h.outside_coincide h1 ha hna (mem_insert_self ..) he hf hnf
    (mem_insert_of_mem (mem_singleton_self _)) hek
  have hu : A ∈ cluster R.graph s.rest F := hc ▸ cluster_self R.graph ha
  have hs : (remaining R.graph (s.live.erase s.U)).Adj s.V F :=
    ⟨hek,mem_erase.mpr ⟨h.adj.ne.symm,h.right⟩,mem_of_mem_erase hf⟩
  exact hs.reachable.trans ((mem_cluster.mp hu).2.mono (remaining_mono R.graph
    (erase_subset s.V (s.live.erase s.U))))

end Reservations.Bands.Region.Step
