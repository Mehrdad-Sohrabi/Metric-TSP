import Reservations.PathCarrierExcess

/-!
# Claim (path:token), the contracted components touched by carriers

When a pair is restored, every principal or side component met by
its unmarked attachments is an occupied component of the rest.
All these components have a common predecessor before removal.
-/
noncomputable section
namespace Reservations.Bands.Region.Step
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Schedule Residual Route
set_option maxHeartbeats 3200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region} {s : Step n}
  {Y X : Finset (Piece n)} {U V : Piece n} {e : Label n} {E : Edges n}

def hits (R : d.Region) (Y X : Finset (Piece n)) :=
  (Y ∩ X).image (cluster R.graph Y)

def CoversEnds (R : d.Region) (E : Edges n) (X : Finset (Piece n)) :=
  ∀ U ∈ R.children, ∀ e ∈ E, e ∈ cutEdges U → U ∈ X

theorem CoversEnds.of_le (h : CoversEnds R E X) {A} (ha : A ≤ E) : CoversEnds R A X :=
  fun U hu e he => h U hu e (Multiset.mem_of_le ha he)

theorem CoversEnds.pair (h : CoversEnds R E X)
    (hu : U ∈ R.children) (hv : V ∈ R.children) (hne : U ≠ V)
    (he : e ∈ E) (hl : e ∈ betweenEdges U V) : U ∈ X ∧ V ∈ X := by
  have hd := R.children_disjoint hu hv hne
  refine ⟨h U hu e he (incident hd hl),h V hv e he (incident hd.symm ?_)⟩
  rwa [Region.swap_between V U]

theorem hits_empty_iff (R : d.Region) : hits R Y X = ∅ ↔ Y ∩ X = ∅ := by
  simp [hits]

theorem hit_cluster {D} (hd : D ∈ clusters R.graph Y) (hu : U ∈ D) (hx : U ∈ X) :
    D ∈ hits R Y X := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hd
  exact mem_image.mpr ⟨U,mem_inter.mpr ⟨(mem_cluster.mp hu).1,hx⟩,(cluster_eq hu).symm⟩

namespace Available
variable (a : s.Available R)
include a

theorem restore_hit (hu : U ∈ s.live) (h : U ∈ X) :
    cluster R.graph s.live U = previous R s s.C ∨
    ∃ D ∈ hits R s.rest X, previous R s D = cluster R.graph s.live U := by
  by_cases hm : U ∈ s.ends
  · obtain ⟨V,hv,hadj⟩ := a.contact hm
    exact .inl (a.origin_eq a.principal hm hv hadj).symm
  have ht := rest_iff.mpr ⟨hu,hm⟩
  exact .inr ⟨_,mem_image.mpr ⟨U,mem_inter.mpr ⟨ht,h⟩,rfl⟩,previous_eq ht⟩

theorem hits_rank {Q : Finset (Finset (Piece n))} (hs : Q ⊆ hits R s.rest X)
    (same : ∀ D ∈ Q, previous R s D = previous R s s.C) :
    (hits R s.live X).card + Q.card ≤ (hits R s.rest X).card+1 := by
  have sub : hits R s.live X ⊆ insert (previous R s s.C)
      ((hits R s.rest X \ Q).image (previous R s)) := by
    intro J hj
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hj
    obtain ⟨hu,hx⟩ := mem_inter.mp hu
    rcases a.restore_hit hu hx with he|⟨D,hd,he⟩
    · exact mem_insert.mpr (.inl he)
    by_cases h : D ∈ Q
    · exact mem_insert.mpr (.inl (he.symm.trans (same D h)))
    exact mem_insert_of_mem (mem_image.mpr ⟨D,mem_sdiff.mpr ⟨hd,h⟩,he⟩)
  have h₁ := (card_le_card sub).trans (card_insert_le _ _)
  have h₂ : ((hits R s.rest X \ Q).image (previous R s)).card ≤
      (hits R s.rest X \ Q).card := card_image_le
  have hh := card_sdiff_add_card_eq_card hs
  omega

theorem hits_increase (X) :
    (hits R s.live X).card ≤ (hits R s.rest X).card+(s.ends ∩ X).card := by
  rcases (s.ends ∩ X).eq_empty_or_nonempty with he|he
  · have sub : hits R s.live X ⊆ (hits R s.rest X).image (previous R s) := by
      intro J hj
      obtain ⟨U,hu,rfl⟩ := mem_image.mp hj
      obtain ⟨hu,hx⟩ := mem_inter.mp hu
      have ht : U ∈ s.rest := rest_iff.mpr ⟨hu,fun h =>
        notMem_empty U (he ▸ mem_inter.mpr ⟨h,hx⟩)⟩
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨U,mem_inter.mpr ⟨ht,hx⟩,rfl⟩,previous_eq ht⟩
    exact ((card_le_card sub).trans card_image_le).trans (Nat.le_add_right _ _)
  have h := a.hits_rank (empty_subset (hits R s.rest X)) (by simp)
  have h₁ := card_pos.mpr he
  omega

end Available
end Reservations.Bands.Region.Step
