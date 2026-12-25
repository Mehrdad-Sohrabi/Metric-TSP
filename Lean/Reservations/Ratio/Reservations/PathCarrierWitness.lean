import Reservations.PathCarrierForest
import Reservations.PathLoadDecomposition

/-!
# Claim (path:token), witnesses in edited components

An edited component supplies an end of an unmarked link. An unedited
component with a carrier supplies an unblocked carrier. We count all
unmarked incident ends at blocked witnesses, with multiplicity.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played.Tracking
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Region.Step Paths.Global Paths.Graphic Route Residual
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} {a : Played P W} (t : a.Tracking)

def edited (a : Played P W) (R : d.Region) := hits R (L.localPlan R).final (a.blocked R)

def byEnds (R : d.Region) : ℝ := ∑ U ∈ a.blocked R, (crossings U (t.pending R):ℝ)

def available (R : d.Region) := (L.localPlan R).final.filter fun U =>
  U ∈ t.nonblocked R ∨ 0 < crossings U (t.pending R)

structure Skeleton (R : d.Region) where
  edges : Labels (L.localPlan R).final.card
  label : Label (L.localPlan R).final.card → Label n
  sub : edges ⊆ (L.localPlan R).F
  acyclic : (edgeGraph edges).IsAcyclic
  exactEdges : t.pending R = copies edges label
  belongs : ∀ e ∈ edges, label e ∈ Paths.Search.labels (L.localPlan R).U e
  covered : ∀ U ∈ a.blocked R, ∃ V ∈ cluster R.graph (L.localPlan R).final U,
    0 < crossings V (t.pending R)
  source : Label (L.localPlan R).final.card → Finset (Piece n)
  fromEdit : ∀ e ∈ edges \ (P.search R).stopped, source e ∈ edited a R
  once : Set.InjOn source ↑(edges \ (P.search R).stopped)

theorem pending_active {U} (hu : U ∈ (L.localPlan R).final)
    (h : 0 < crossings U (t.pending R)) : U ∈ t.carriers R := by
  refine mem_filter.mpr ⟨(L.localPlan R).final_sub hu,?_⟩
  rw [t.sources R]
  omega

theorem available_count (R : d.Region) :
    ((t.available R).card:ℝ) ≤ ((t.nonblocked R ∩ (L.localPlan R).final).card:ℝ) +
      t.byEnds R := by
  have hs : t.available R \ a.blocked R ⊆ t.nonblocked R ∩ (L.localPlan R).final := by
    intro U hu
    obtain ⟨hu,hb⟩ := mem_sdiff.mp hu
    obtain ⟨hu,he⟩ := mem_filter.mp hu
    exact mem_inter.mpr ⟨he.elim id (fun h => mem_sdiff.mpr ⟨t.pending_active hu h,hb⟩),hu⟩
  have h₁ : ((t.available R ∩ a.blocked R).card:ℝ) ≤ t.byEnds R := by
    rw [← mul_one ((t.available R ∩ a.blocked R).card:ℝ),← nsmul_eq_mul,← sum_const]
    refine (sum_le_sum (g := fun U => (crossings U (t.pending R):ℝ)) ?_).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => Nat.cast_nonneg _))
    intro U hu
    obtain ⟨ha,hb⟩ := mem_inter.mp hu
    have hh := (mem_filter.mp ha).2.resolve_left (fun hn => (mem_sdiff.mp hn).2 hb)
    exact_mod_cast hh
  have he : ((t.available R).card:ℝ) = ((t.available R ∩ a.blocked R).card:ℝ) +
      ((t.available R \ a.blocked R).card:ℝ) := by
    exact_mod_cast (card_inter_add_card_sdiff (t.available R) (a.blocked R)).symm
  rw [he,add_comm]
  exact add_le_add (Nat.cast_le.mpr (card_le_card hs)) h₁

namespace Skeleton
variable {t} (z : t.Skeleton R)

theorem card : (t.pending R).card = z.edges.card := by
  rw [z.exactEdges]
  simp [copies]

include z in
theorem size : (t.pending R).card ≤ (P.search R).stopped.card + (edited a R).card := by
  have hs : (z.edges \ (P.search R).stopped).image z.source ⊆ edited a R := by
    intro C hc
    obtain ⟨e,he,rfl⟩ := mem_image.mp hc
    exact z.fromEdit e he
  have h := card_le_card hs
  rw [card_image_iff.mpr z.once] at h
  rw [z.card]
  have h₁ := card_inter_add_card_sdiff z.edges (P.search R).stopped
  have h₂ := card_le_card (show z.edges ∩ (P.search R).stopped ⊆ (P.search R).stopped from
    inter_subset_right)
  omega

theorem ends (i j) (he : s(i,j) ∈ z.edges) :
    (L.localPlan R).U i ∈ t.available R ∧ (L.localPlan R).U j ∈ t.available R := by
  have h := z.belongs _ he
  have hd := (L.localPlan R).adjacency_apart _ _ (z.sub he)
  have hmem : z.label s(i,j) ∈ t.pending R := z.exactEdges.symm ▸ mem_copies.mpr ⟨_,he,rfl⟩
  have hit (U) (hu : z.label s(i,j) ∈ cutEdges U) : 0 < crossings U (t.pending R) := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact (show z.label s(i,j) ∉ cutEdges U from by
      have hn : (t.pending R).filter (fun e => e ∈ cutEdges U) = 0 := Multiset.card_eq_zero.mp hz
      intro hc
      have hi := Multiset.mem_filter.mpr ⟨hmem,hc⟩
      rw [hn] at hi
      simp at hi) hu
  refine ⟨mem_filter.mpr ⟨(L.localPlan R).U_mem _,.inr (hit _ (Route.incident hd h))⟩,
    mem_filter.mpr ⟨(L.localPlan R).U_mem _,.inr (hit _ (Route.incident hd.symm ?_))⟩⟩
  rw [Region.swap_between]
  exact h

include z in
theorem rank :
    ((t.pending R).card:ℝ) + (hits R (L.localPlan R).final (t.carriers R)).card ≤
      (t.nonblocked R ∩ (L.localPlan R).final).card + t.byEnds R := by
  have hs : hits R (L.localPlan R).final (t.carriers R) ⊆
      hits R (L.localPlan R).final (t.available R) := by
    intro D hd
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hd
    obtain ⟨hu,hc⟩ := mem_inter.mp hu
    by_cases hb : U ∈ a.blocked R
    · obtain ⟨V,hv,h⟩ := z.covered U hb
      have h₁ := (mem_cluster.mp hv).1
      exact mem_image.mpr ⟨V,mem_inter.mpr ⟨h₁,mem_filter.mpr ⟨h₁,.inr h⟩⟩,(cluster_eq hv).symm⟩
    exact mem_image.mpr ⟨U,mem_inter.mpr ⟨hu,mem_filter.mpr ⟨hu,.inl (mem_sdiff.mpr ⟨hc,hb⟩)⟩⟩,rfl⟩
  rw [z.card]
  refine le_trans ?_ (t.available_count R)
  exact_mod_cast (L.localPlan R).rank_at_ends z.sub z.acyclic (filter_subset _ _) z.ends hs

end Skeleton
end Reservations.Grid.PriceFamily.Played.Tracking
