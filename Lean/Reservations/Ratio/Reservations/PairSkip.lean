import Reservations.PairTour

/-!
# Skipping an arbitrary set of removals
Replaying a retained pair on a larger set of live children enlarges the
old principal component. Optimizing again over the orientations and the
components is enough to preserve feasibility and improve its rate.
-/
noncomputable section
namespace Reservations.Bands.Region
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1250000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {s t : Step n} {A W : Finset (Piece n)}

namespace Step

theorem rest_iff {U : Piece n} : U ∈ s.rest ↔ U ∈ s.live ∧ U ∉ s.ends := by
  simp only [rest,ends,mem_erase,mem_insert,mem_singleton,not_or]
  tauto

theorem alt_pair (h : t.ends = s.ends) (x : Vec n) :
    (t.trial x).x = (s.trial x).x ∧
      (t.trial x).large = (s.trial x).large ∧
      (t.trial x).left + (t.trial x).right = (s.trial x).left + (s.trial x).right ∧
      betweenEdges t.U t.V = betweenEdges s.U s.V := by
  rcases alternatives h with ⟨hu,hv⟩|⟨hu,hv⟩
  · simp [trial,Incidence.attempt,Incidence.Trial.large,hu,hv]
  · simp only [trial,Incidence.attempt,Incidence.Trial.large,hu,hv]
    exact ⟨pairSum_comm _ _ _,max_comm _ _,add_comm _ _,swap_between _ _⟩

theorem Choice.inherit_eligibility (h : s.Choice R) (he : t.ends = s.ends)
    (hz : (s.trial x).z ≤ (t.trial x).z) : (t.trial x).eligible Incidence.paperPolicy := by
  have hs := h.eligible
  obtain ⟨hx,hm,-⟩ := alt_pair he x
  refine ⟨?_,?_,?_⟩
  · rcases alternatives he with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;>
      simp only [trial,Incidence.attempt,hu,hv]
    · exact hs.1
    · exact hs.1.symm
  · unfold Incidence.Trial.z at hz
    rw [hx] at hz
    linarith only [hz,hs.2.1]
  · rw [hm]
    exact hs.2.2.trans hz

theorem Choice.enlarge (h : s.Choice R) (hx : x ∈ subtourLP n)
    (hl : s.live ⊆ A) (hr : A ⊆ R.children) :
    ∃ t : Step n, t.live = A ∧ t.Available R ∧ t.ends = s.ends ∧
      (s.trial x).z ≤ (t.trial x).z := by
  obtain ⟨a,ha,he⟩ := h.comp
  let C := Exposure.component R.graph (A.erase s.U) s.V a
  have hm : s.rest ⊆ (A.erase s.U).erase s.V := by
    intro B hb
    obtain ⟨hb,hb'⟩ := mem_erase.mp hb
    exact mem_erase.mpr ⟨hb,mem_erase.mpr ⟨(mem_erase.mp hb').1,hl (mem_erase.mp hb').2⟩⟩
  have hc : s.C ⊆ C := by
    intro B hb
    rw [he] at hb
    obtain ⟨hB,hadj⟩ := Exposure.mem_component.mp hb
    exact Exposure.mem_component.mpr ⟨hm hB,hadj.mono (Exposure.remaining_mono _ hm)⟩
  let t : Step n := ⟨A,s.U,s.V,C⟩
  have ht : t.Available R := by
    obtain ⟨B,hb,hh⟩ := h.touchU
    obtain ⟨D,hd,h'⟩ := h.touchV
    exact ⟨hr,hl h.left,hl h.right,h.adj,⟨a,hm ha,rfl⟩,⟨B,hc hb,hh⟩,⟨D,hc hd,h'⟩⟩
  refine ⟨t,rfl,ht,rfl,?_⟩
  have hs : betweenEdges s.U (s.C.biUnion id) ⊆ betweenEdges t.U (t.C.biUnion id) := by
    intro e he
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    obtain ⟨B,hb,hv⟩ := mem_biUnion.mp hv
    exact mem_betweenEdges_pair.mpr (.inl ⟨hu,mem_biUnion.mpr ⟨B,hc hb,hv⟩⟩)
  have hh := Schedules.mass_sub hx hs
  rw [sum_betweenEdges x h.toAvailable.leftC,sum_betweenEdges x ht.leftC] at hh
  simp only [trial,Incidence.attempt,Incidence.Trial.z,Incidence.outsideMass,t] at hh ⊢
  linarith only [hh]

theorem Choice.replay (h : s.Choice R) (hx : x ∈ subtourLP n)
    (hl : s.live ⊆ A) (hr : A ⊆ R.children) :
    ∃ t : Step n, t.live = A ∧ t.Choice R ∧ t.ends = s.ends ∧
      (s.trial x).z ≤ (t.trial x).z := by
  obtain ⟨q,hq,hq',he,hz⟩ := h.enlarge hx hl hr
  let S := univ.filter (fun t : Step n => t.live = A ∧ t.Available R ∧ t.ends = s.ends)
  have hmem : q ∈ S := mem_filter.mpr ⟨mem_univ _,hq,hq',he⟩
  obtain ⟨t,ht,hmax⟩ := S.exists_max_image (fun t => (t.trial x).z) ⟨q,hmem⟩
  obtain ⟨hA,hg,hE⟩ := (mem_filter.mp ht).2
  have hz' := hz.trans (hmax q hmem)
  refine ⟨t,hA,⟨hg,h.inherit_eligibility hE hz',?_⟩,hE,hz'⟩
  intro u hl' hu he'
  exact hmax u (mem_filter.mpr ⟨mem_univ _,hl'.trans hA,hu,he'.trans hE⟩)

end Step

namespace Schedule
variable (q : Schedule R R.children) (S : Finset (Step n))

def liveAt (s : Step n) := R.children.filter fun U =>
  ∀ t ∈ S, s.live ⊆ t.rest → U ∉ t.ends

def residual := R.children.filter fun U => ∀ t ∈ S, U ∉ t.ends

theorem enlarge_live (hs : s ∈ q.steps) : s.live ⊆ liveAt (R := R) S s :=
  fun _ hu => mem_filter.mpr ⟨q.initial s hs hu,
    fun _ _ h => (Step.rest_iff.mp (h hu)).2⟩

theorem unique_ends {W : Finset (Piece n)} (q : Schedule R W)
    (hs : s ∈ q.steps) (ht : t ∈ q.steps) (he : s.ends = t.ends) : s = t := by
  by_contra h
  have h₁ : s.U ∈ t.ends := he ▸ (mem_insert_self _ _ : s.U ∈ s.ends)
  have h₂ : s.U ∈ s.ends := mem_insert_self _ _
  rcases q.order _ hs _ ht h with hl | hl
  · exact (Step.rest_iff.mp (hl (Step.ends_sub (q.selected t ht).toAvailable h₁))).2 h₂
  · exact (Step.rest_iff.mp (hl (q.selected s hs).left)).2 h₁

structure Replay (q : Schedule R R.children) (S : Finset (Step n)) where
  plan : Schedule R R.children
  move : Step n → Step n
  steps : plan.steps = S.image move
  ends : ∀ s ∈ S, (move s).ends = s.ends
  rate : ∀ s ∈ S, (s.trial x).z ≤ ((move s).trial x).z

theorem thin (hx : x ∈ subtourLP n) (hsub : S ⊆ q.steps) : Nonempty (Replay q S) := by
  have aux (s : Step n) (hs : s ∈ S) := (q.selected s (hsub hs)).replay hx
    (q.enlarge_live S (hsub hs)) (filter_subset _ _)
  have ex (s : Step n) : ∃ t, s ∈ S → (t : Step n).live = liveAt (R := R) S s ∧
      t.Choice R ∧ t.ends = s.ends ∧ (s.trial x).z ≤ (t.trial x).z := by
    by_cases hs : s ∈ S
    · obtain ⟨t,ht⟩ := aux s hs
      exact ⟨t,fun _ => ht⟩
    · exact ⟨s,fun h => (hs h).elim⟩
  choose move hm using ex
  have order (s) (hs : s ∈ S) (t) (ht : t ∈ S) (hl : s.live ⊆ t.rest) :
      (move s).live ⊆ (move t).rest := by
    intro U hu
    rw [(hm _ hs).1] at hu
    obtain ⟨hU,hU'⟩ := mem_filter.mp hu
    rw [Step.rest_iff,(hm _ ht).1,(hm _ ht).2.2.1]
    exact ⟨mem_filter.mpr ⟨hU,fun a ha h => hU' a ha (hl.trans (t.rest_sub.trans h))⟩,hU' t ht hl⟩
  refine ⟨⟨⟨S.image move,residual (R := R) S,?_,?_,filter_subset _ _,?_,?_,?_⟩,
    move,rfl,fun s hs => (hm _ hs).2.2.1,fun s hs => (hm _ hs).2.2.2⟩⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact (hm _ hs).2.1
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    rw [(hm _ hs).1]
    exact filter_subset _ _
  · intro t ht U hU
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    obtain ⟨hU,h⟩ := mem_filter.mp hU
    rw [Step.rest_iff,(hm _ hs).1,(hm _ hs).2.2.1]
    exact ⟨mem_filter.mpr ⟨hU,fun a ha _ => h a ha⟩,h s hs⟩
  · intro t ht u hu hne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    exact (q.order a (hsub ha) b (hsub hb) (fun h => hne (congrArg move h))).imp
      (order b hb a ha) (order a ha b hb)
  · intro U hU
    by_cases he : ∃ t ∈ S, U ∈ t.ends
    · obtain ⟨t,ht,h⟩ := he
      exact .inr ⟨move t,mem_image_of_mem _ ht,by rw [(hm _ ht).2.2.1]; exact h⟩
    · exact .inl (mem_filter.mpr ⟨hU,fun t ht h => he ⟨t,ht,h⟩⟩)

end Schedule
end Reservations.Bands.Region
