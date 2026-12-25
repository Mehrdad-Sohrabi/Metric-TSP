import Reservations.SiteChronologicalCover
import Reservations.SiteCountLarge
import Reservations.HeadT1Support
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The two-sided cut test for stopping a removed member (§12)

If at most one unit leaves a root-free member outside the specified
connected set, neither side of a wall avoiding that member can have
a short cut. The side containing the old root is paid directly by
the twin link when the new root lies on the opposite side.
-/
noncomputable section
namespace Reservations.Assembly.Stop
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Pricing Grid Laminar Twins
set_option maxHeartbeats 2400000
variable {n : ℕ} {x : Vec n} {U B D : Finset (Fin n)}

theorem right_mono (hx : x ∈ subtourLP n) (U : Finset (Fin n)) (h : B ⊆ D) :
    pairSum x U B ≤ pairSum x U D := by
  unfold pairSum
  exact sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg h (fun v _ _ => hx.1 _)

theorem from_side (hx : x ∈ subtourLP n) (hb : B.Nonempty) (hb' : B ≠ univ)
    (hd : Disjoint U B) (hc : Disjoint U D) (hs : Disjoint B D)
    (hu : cutSum x U - pairSum x U D ≤ 1) :
    1 ≤ pairSum x B (U ∪ B)ᶜ := by
  have he : Bᶜ = U ∪ (U ∪ B)ᶜ := by
    ext k
    have h : k ∈ U → k ∉ B := fun hm => disjoint_left.mp hd hm
    simp only [mem_compl,mem_union]
    tauto
  have hf : Disjoint U (U ∪ B)ᶜ := disjoint_left.mpr fun _ h h' =>
    mem_compl.mp h' (mem_union_left _ h)
  have hm : B ∪ D ⊆ Uᶜ := by
    intro k hk
    refine mem_compl.mpr fun h => ?_
    exact (mem_union.mp hk).elim (disjoint_left.mp hd h) (disjoint_left.mp hc h)
  have h₁ := right_mono hx U hm
  rw [pairSum_union_right x U hs,← cutSum_eq_pairSum] at h₁
  have h₂ := hx.2.2 B hb hb'
  rw [cutSum_eq_pairSum,he,pairSum_union_right x B hf,pairSum_comm x B U] at h₂
  linarith only [hu,h₁,h₂]

theorem across_cut (hx : x ∈ subtourLP n) (hb : B.Nonempty)
    (hd : Disjoint U B) (hc : Disjoint U D) (hs : D ⊆ B ∨ Disjoint B D)
    (hne : ((U ∪ B)ᶜ).Nonempty) (hu : cutSum x U - pairSum x U D ≤ 1) :
    1 ≤ pairSum x B (U ∪ B)ᶜ := by
  rcases hs with h|h
  · have h₀ : Disjoint U (U ∪ B)ᶜ := disjoint_left.mpr fun _ hi hj =>
      mem_compl.mp hj (mem_union_left _ hi)
    have h₁ : Disjoint (U ∪ B)ᶜ D := disjoint_left.mpr fun _ hi hj =>
      mem_compl.mp hi (mem_union_right _ (h hj))
    have h₂ : (U ∪ B)ᶜ ≠ univ := by
      obtain ⟨b,hb⟩ := hb
      intro he
      exact mem_compl.mp (he.symm ▸ mem_univ b : b ∈ (U ∪ B)ᶜ) (mem_union_right _ hb)
    have he : (U ∪ (U ∪ B)ᶜ)ᶜ = B := by
      ext k
      have hh : k ∈ U → k ∉ B := fun h => disjoint_left.mp hd h
      simp only [mem_compl,mem_union]
      tauto
    rw [pairSum_comm]
    simpa only [he] using from_side hx hne h₂ h₀ hc h₁ hu
  obtain ⟨b,hb'⟩ := hne
  have ht : B ≠ univ := fun he => mem_compl.mp hb' (mem_union_right _ (he.symm ▸ mem_univ b))
  exact from_side hx hb ht hd hc h hu

theorem pull_is_lift {r : Fin n} (hr : r ∉ U) : pull r U = Family.lift U := by
  rw [pull_away hr]
  ext k
  rw [mem_image,Family.mem_lift]

theorem split_floor (hx : x ∈ subtourLP n) {r : Fin n} (hr : r ∉ U)
    (hc : Disjoint U D) (hu : cutSum x U - pairSum x U D ≤ 1)
    {A : Finset (Fin (n+1))} (ha : A.Nonempty) (hl : Fin.last n ∉ A)
    (hd : Disjoint (Family.lift U) A) (hs : Family.lift D ⊆ A ∨ Disjoint A (Family.lift D)) :
    1 ≤ pairSum (splitPoint x r) A (Family.lift U ∪ A)ᶜ := by
  have hfeas := split_feasible hx r
  have hv : Fin.last n ∈ (Family.lift U ∪ A)ᶜ :=
    mem_compl.mpr fun h => (mem_union.mp h).elim (Family.last_not U) hl
  by_cases h : r.castSucc ∈ A
  · have h₁ := right_mono hfeas A (singleton_subset_iff.mpr hv)
    have h₂ := right_mono hfeas {Fin.last n} (singleton_subset_iff.mpr h)
    rw [pairSum_comm _ A {Fin.last n}] at h₁
    have he : pairSum (splitPoint x r) {Fin.last n} {r.castSucc} = 1 := by
      rw [pairSum_comm,pairSum,sum_singleton,sum_singleton]
      exact (twin_link x x r).1
    exact he.ge.trans (h₂.trans h₁)
  have hU := pull_is_lift hr
  have hh : cutSum (splitPoint x r) (Family.lift U) -
      pairSum (splitPoint x r) (Family.lift U) (pull r D) ≤ 1 := by
    rw [← hU,pull_cut,pull_pair x r U D hc]
    exact hu
  have hk : Disjoint (Family.lift U) (pull r D) := by
    rw [← hU]
    exact disjoint_left.mpr fun _ h₁ h₂ => disjoint_left.mp hc (mem_pull.mp h₁) (mem_pull.mp h₂)
  refine across_cut hfeas ha hd hk ?_ ⟨_,hv⟩ hh
  rcases hs with hs|hs
  · have hn : r ∉ D := fun h' => h (hs (Family.mem_lift.mpr ⟨r,h',rfl⟩))
    exact .inl ((pull_is_lift hn).trans_le hs)
  refine .inr (disjoint_left.mpr fun k hk hd => ?_)
  rcases eq_castSucc_or_eq_last k with ⟨u,rfl⟩|rfl
  · have hu : u ∈ D := by simpa using hd
    exact disjoint_left.mp hs hk (Family.mem_lift.mpr ⟨u,hu,rfl⟩)
  exact hl hk

end Reservations.Assembly.Stop
