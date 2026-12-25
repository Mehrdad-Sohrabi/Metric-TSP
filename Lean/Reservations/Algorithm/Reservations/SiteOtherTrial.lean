import Reservations.SiteOtherComponent
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The competing trial through a nonprincipal neighbour (§12, pair:count)

Deleting the first member and a vertex off C₀ keeps the second
member connected to all of C₀. Whenever the deleted vertex was
reachable from the second member after the first deletion, this
gives a competing trial of rate at least 1−b.
-/
noncomputable section
namespace Reservations.Bands.Region.Step
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
open Residual Exposure
set_option maxHeartbeats 2550000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d} {s : Step n}
  {A F : Piece n}

theorem Available.partner_alt (h : s.Available R) (ha : A ∈ s.rest) :
    s.V ∈ (s.contactStep R A).C := by
  have hV : s.V ∈ s.live.erase s.U := mem_erase.mpr ⟨h.adj.ne.symm,h.right⟩
  exact mem_component.mpr ⟨mem_erase.mpr ⟨(ne_of_mem_erase ha).symm,hV⟩,
    SimpleGraph.Reachable.refl _⟩

theorem Available.alternate_avail (h : s.Available R)
    (ha : A ∈ s.rest) (he : R.graph.Adj s.U A)
    (hr : (remaining R.graph (s.live.erase s.U)).Reachable s.V A) :
    (s.contactStep R A).Available R := by
  have hV := (mem_component.mp (h.partner_alt ha)).1
  obtain ⟨b,hb,hab,hv⟩ := neighbor_of_reachable R.graph (s.live.erase s.U) hV hr
  exact ⟨h.sub,h.left,s.rest_sub ha,he,⟨s.V,hV,rfl⟩,⟨s.V,h.partner_alt ha,h.adj⟩,
    ⟨b,mem_component.mpr ⟨hb,hv⟩,hab⟩⟩

theorem Available.alternate_keeps (h : s.Available R) (ha : A ∈ s.rest) (hna : A ∉ s.C) :
    insert s.V s.C ⊆ (s.contactStep R A).C := by
  refine insert_subset (h.partner_alt ha) ?_
  intro t ht
  obtain ⟨b,hb,hvb⟩ := h.touchV
  let S := (s.live.erase s.U).erase A
  have hc (v) (hv : v ∈ s.C) : v ∈ S :=
    mem_erase.mpr ⟨fun he => hna (he ▸ hv),mem_of_mem_erase (h.C_sub hv)⟩
  have hr : (remaining R.graph s.rest).Reachable b t :=
    (mem_cluster.mp (show t ∈ cluster R.graph s.rest b from cluster_at h.principal hb ▸ ht)).2
  have he : (remaining R.graph S).Adj s.V b :=
    ⟨hvb,(mem_component.mp (h.partner_alt ha)).1,hc b hb⟩
  have hh := Bands.propagate_reachable hr
    (fun v => v ∈ s.C ∧ (remaining R.graph S).Reachable s.V v)
    ⟨hb,he.reachable⟩ (fun u v hu huv => by
      have hv : v ∈ s.C := by
        rw [cluster_at h.principal hu.1]
        exact mem_cluster.mpr ⟨huv.2.2,huv.reachable⟩
      have ha' : (remaining R.graph S).Adj u v := ⟨huv.1,hc u hu.1,hc v hv⟩
      exact ⟨hv,hu.2.trans ha'.reachable⟩)
  exact mem_component.mpr ⟨hc t ht,hh.2⟩

theorem Available.alternate_price (h : s.Available R) (hx : x ∈ subtourLP n)
    (ha : A ∈ s.rest) (hna : A ∉ s.C) (ht : (s.contactStep R A).Available R) :
    ((s.contactStep R A).trial x).x + ((s.contactStep R A).trial x).b ≤ (s.trial x).b := by
  have hv : s.V ∉ s.C := fun hm => ne_of_mem_erase (h.C_sub hm) rfl
  have hh : pairSum x s.U s.V + pairSum x s.U (s.C.biUnion id) ≤
      pairSum x s.U ((s.contactStep R A).C.biUnion id) := by
    rw [← R.union_mass s.U (C_children ht),← R.union_mass s.U (C_children h),← sum_insert hv]
    exact sum_le_sum_of_subset_of_nonneg (h.alternate_keeps ha hna) fun _ _ _ => pairSum_nonneg hx.1 _ _
  change pairSum x s.U A + (cutSum x s.U - pairSum x s.U A -
    pairSum x s.U ((s.contactStep R A).C.biUnion id)) ≤
      cutSum x s.U - pairSum x s.U s.V - pairSum x s.U (s.C.biUnion id)
  linarith only [hh]

theorem Available.off_lower (h : s.Available R) (hx : x ∈ subtourLP n)
    (hm : s.Maximal R) (hb : (s.trial x).b ≤ Incidence.paperPolicy.θ)
    (hz : (s.trial x).z ≤ 0.260) (h1 : s.increase R = 1)
    (ha : A ∈ s.rest) (hna : A ∉ s.C) (he : R.graph.Adj s.U A)
    (hf : F ∈ s.rest) (hnf : F ∉ s.C) (hek : R.graph.Adj s.V F) :
    Incidence.paperPolicy.y < cutSum x s.U - 2 ∧ Incidence.paperPolicy.y < cutSum x A - 2 := by
  have ht := h.alternate_avail ha he (h.alternate_reach h1 ha hna he hf hnf hek)
  have hk := h.alternate_price hx ha hna ht
  have hp : 0 ≤ ((s.contactStep R A).trial x).x := pairSum_nonneg hx.1 _ _
  have hl : ((s.contactStep R A).trial x).b ≤ Incidence.paperPolicy.θ := by
    linarith only [hb,hp,hk]
  have hu : Incidence.paperPolicy.θ < 1-0.260 := by
    change (Column.theta:ℝ) < 1-0.260
    norm_num [Column.theta]
  have hfH : Incidence.paperPolicy.fH ≤ 0.260 := by
    change (Column.fH:ℝ) ≤ 0.260
    norm_num [Column.fH]
  have hrate : 0.260 < ((s.contactStep R A).trial x).z := by
    rw [Incidence.Trial.z]
    linarith only [hk,hb,hu]
  have hsmall : ¬ (((s.contactStep R A).trial x).left ≤ Incidence.paperPolicy.y ∨
      ((s.contactStep R A).trial x).right ≤ Incidence.paperPolicy.y) := by
    intro hsm
    have hq := (Incidence.paperPolicy.threshold_le_fH ((s.contactStep R A).trial x).large).trans (hfH.trans hrate.le)
    exact hrate.not_ge ((hm (s.contactStep R A) rfl ht ⟨hsm,hl,hq⟩).trans hz)
  exact ⟨lt_of_not_ge fun hu => hsmall (.inl hu),lt_of_not_ge fun hv => hsmall (.inr hv)⟩

end Reservations.Bands.Region.Step
