import Reservations.PathPendingGap

/-! # Section 6.3, finite optimization over all sparse responses

The tests at the two orientations of one child cannot supply two
positive credits. Thus an arbitrary sparse set on the strictly
positive support can be realized simultaneously on the original tree.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}
  {U V W p t : Piece n} {l : Label q.final.card → Label n} {G : Edges n}
  {e : Label q.final.card} {z : q.EditJump H J U}

open Paths.Polygon.Problem (ζ)
namespace Packing

def possible (R : d.Region) (J : Finset (Piece n)) (w : Piece n → ℝ) :=
  (J.filter (fun U => 0 < w U)).powerset.filter (Sparse R.graph)

theorem nonempty (R : d.Region) (J : Finset (Piece n)) (w) :
    (possible R J w).Nonempty := by
  exact ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Sparse]⟩⟩

def best (R : d.Region) (J : Finset (Piece n)) (w : Piece n → ℝ) :=
  ((possible R J w).image (fun F => ∑ V ∈ F, w V)).max'
    ((nonempty R J w).image _)

theorem dominates (R : d.Region) (w : Piece n → ℝ) {F}
    (hf : F ⊆ J) (hs : Sparse R.graph F) (hp : ∀ V ∈ F, 0 < w V) :
    (∑ V ∈ F, w V) ≤ best R J w := by
  have hm : F ∈ possible R J w := mem_filter.mpr ⟨mem_powerset.mpr
    (fun V h => mem_filter.mpr ⟨hf h,hp V h⟩),hs⟩
  exact le_max' _ _ (mem_image_of_mem (fun S : Finset (Piece n) => ∑ V ∈ S, w V) hm)

theorem realize (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (tree : q.OnTree H J l) (w : Piece n → ℝ)
    (pos : ∀ U ∈ J, 0 < w U → 0 < q.prize H J U) :
    ∃ ok, ∃ a : q.BlockChoice H J ok,
      (∀ U ∈ a.selected, 0 < w U) ∧ (∑ U ∈ J, w U) ≤ 3*∑ U ∈ a.selected, w U ∧
        (∑ U ∈ a.selected, w U) = best R J w := by
  obtain ⟨_,C,hc,hq⟩ := q.weighted_choice hx hj tree w pos
  have third := hq.trans (mul_le_mul_of_nonneg_left
    (dominates R w C.system.sub C.free hc) (by norm_num))
  obtain ⟨D,hD,hval⟩ : ∃ D ∈ possible R J w, (∑ U ∈ D, w U) = best R J w :=
    mem_image.mp (max'_mem _ _)
  obtain ⟨hD,hg⟩ := mem_filter.mp hD
  let W := J.filter fun U => 0 < w U
  have hd : D ⊆ W := mem_powerset.mp hD
  have ex : ∀ U ∈ W, ∃ p t, U ∈ q.ordinary ∧
      Interior R.graph (q.indexed H) J U p t ∧ Testable R.graph (q.indexed H) J U p t ∧
      q.prize H J U = q.testCredit U p := by
    intro U hu
    have hp := pos U (mem_filter.mp hu).1 (mem_filter.mp hu).2
    obtain ⟨V,hv,hc⟩ := q.positive_prize hx (mem_filter.mp hj).1 hp
    obtain ⟨_,ho,X,ha,ht⟩ := q.options_mem.mp hv
    exact ⟨V,X,ho,ha,ht,hc⟩
  choose! p t hp using ex
  let sys : Candidates R.graph (q.indexed H) J W p t :=
    ⟨fun _ hu => (hp _ hu).2.1,fun _ hu => (hp _ hu).2.2.1⟩
  have h₀ (U) (hu : U ∈ D) := (mem_filter.mp (hd hu)).2
  have h₁ (U : Piece n) (hu : U ∈ D) : 0 < q.prize H J U :=
    pos U (sys.sub (hd hu)) (h₀ _ hu)
  have he (U : Piece n) (hu : U ∈ D) := (hp _ (hd hu)).2.2.2
  refine ⟨fun U => U ∈ D,⟨D,p,t,sys.restrict hd,hg,fun _ hu => ⟨(hp _ (hd hu)).1,hu⟩,
    fun U hu => he U hu ▸ h₁ U hu,he,?_⟩,h₀,?_,hval⟩
  · convert_to (∑ U ∈ J.filter (fun U => U ∈ D), q.prize H J U) ≤ _ using 1
    · rw [sum_filter]; apply sum_congr rfl; intro X _; by_cases h : X ∈ D <;> simp [h]
    rw [filter_mem_eq_inter,inter_eq_right.mpr (hd.trans sys.sub),
      ← sum_congr rfl he]
    have hn : 0 ≤ ∑ U ∈ D, q.prize H J U := sum_nonneg fun _ _ => q.prize_nn _ _ _
    linarith only [hn]
  rw [hval]
  exact third

def twoColors (R : d.Region) (J : Finset (Piece n)) (w : Piece n → ℝ) : Prop :=
  ∃ P : Piece n → Prop, ∀ U ∈ J, 0 < w U → ∀ V ∈ J, 0 < w V →
    R.graph.Adj U V → ¬(P U ↔ P V)

theorem half (w : Piece n → ℝ) (h : twoColors R J w) :
    ζ*(∑ U ∈ J, w U) ≤ best R J w := by
  obtain ⟨P,sep⟩ := h
  let F := J.filter fun U => 0 < w U
  have side (p : Piece n → Prop) [DecidablePred p] (hp : ∀ U V, p U → p V → (P U ↔ P V)) :
      (∑ U ∈ F.filter p, w U) ≤ best R J w := by
    refine dominates R w ((filter_subset _ _).trans (filter_subset _ _)) ?_
      (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
    intro U hu V hv he
    obtain ⟨hu,hpu⟩ := mem_filter.mp hu
    obtain ⟨hv,hpv⟩ := mem_filter.mp hv
    obtain ⟨hu,hw⟩ := mem_filter.mp hu
    obtain ⟨hv,hw'⟩ := mem_filter.mp hv
    exact sep U hu hw V hv hw' he (hp U V hpu hpv)
  have h₁ := side P (fun _ _ hp hq => iff_of_true hp hq)
  have h₂ := side (fun U => ¬P U) (fun _ _ hp hq => iff_of_false hp hq)
  have h₃ : (∑ U ∈ J, w U) ≤ ∑ U ∈ F, w U := by
    unfold F
    rw [sum_filter]
    exact sum_le_sum fun U _ => by split; exact le_rfl; exact le_of_not_gt ‹_›
  have hn : 0 ≤ ∑ U ∈ F, w U := sum_nonneg fun _ hu => (mem_filter.mp hu).2.le
  have hsum : (∑ U ∈ F, w U) ≤ best R J w + best R J w :=
    (sum_filter_add_sum_filter_not F P w).symm.trans_le (add_le_add h₁ h₂)
  linarith only [mul_le_mul_of_nonneg_left h₃ zeta_nn,
    mul_le_mul_of_nonneg_right third_difference.2.1 hn,hn,hsum]

theorem twoColors.mono {u w : Piece n → ℝ} (h : twoColors R J w)
    (sub : ∀ V ∈ J, 0 < u V → 0 < w V) : twoColors R J u := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun U hu hU V hv hV => hp U hu (sub U hu hU) V hv (sub V hv hV)⟩

end Packing
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Packing.realize
#print axioms Reservations.Bands.Region.Schedule.Packing.half
