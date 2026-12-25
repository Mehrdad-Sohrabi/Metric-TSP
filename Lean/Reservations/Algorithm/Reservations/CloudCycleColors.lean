import Reservations.CloudJointTriangles
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Counting fragmented sites in the early prefix

Every prefix component is connected through final children. Deleting
a child outside it therefore preserves its paths in the local graph.
This permits the separation count at any time in the band, in
particular before the final components have formed.
-/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
set_option maxHeartbeats 1600000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i : Fin L.m} {S : Finset (Fin L.m)} {t : ℝ}

theorem prefix_connected (w : Band d (L.site i).level t) :
    Connected L i (part L t) := by
  intro U hu V hv same Z outside
  let K := part L t U
  have loc : Located L (L.site i).level t K := ⟨i,U,rfl,hu,rfl⟩
  have u := part_member w (i:=i) rfl hu (show part L t U = K from rfl)
  have v := part_member w (i:=i) rfl hv same.symm
  have subset := Discount.Cutoff.final w (i:=i) rfl hu (show part L t U = K from rfl)
  refine Bypass.shore_path w (K:=K) ?_ (loc.connected U u V v)
  intro A ha
  refine mem_erase.mpr ⟨?_,(L.localPlan _).after _ (L.in_plan i) (subset ha)⟩
  intro eq
  subst A
  exact outside (Bypass.shore_eq w loc ha).symm

theorem prefix_count (full : ∀ R, (L.localPlan R).Full)
    (reg : ∀ i ∈ S, L.site i = R) (far : ∀ i ∈ S, farClass L i)
    (w : Band d R.level t) (third : ∀ i ∈ S, Exceptional L i (part L t)) (ne : S.Nonempty) :
    S.card + 2 ≤ ((L.localPlan R).final.image (part L t)).card := by
  have glue : ∀ i ∈ S, Connected L i (part L t) := by
    intro i hi
    exact prefix_connected (by rw [reg i hi];exact w)
  refine exceptional_count (colors full reg far glue third) ?_ ne
  intro i hi k hk
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hk
  have h := stays hu
  rw [reg i hi] at h
  exact mem_image_of_mem _ h

theorem early_count (full : ∀ R, (L.localPlan R).Full)
    (reg : ∀ i ∈ S, L.site i = R) (far : ∀ i ∈ S, farClass L i)
    (third : ∀ i ∈ S, Exceptional L i (part L (Bands.Schedules.ceiling d (L.site i).level 0.025))) (ne : S.Nonempty) :
    S.card + 2 ≤ ((L.localPlan R).final.image
      (part L (Bands.Schedules.ceiling d R.level 0.025))).card := by
  have w : Band d R.level (Bands.Schedules.ceiling d R.level 0.025) :=
    ⟨(Windows.floor_ge _ _).trans_lt
      (lt_mul_of_one_lt_right (Windows.floor_pos _ _) (by norm_num : (1:ℝ) < 1 + 0.025)),
      (Windows.inside_band _ _ (by norm_num : (0.025:ℝ) ≤ 0.07204)).le⟩
  refine prefix_count full reg far w ?_ ne
  intro j hj
  have h := third j hj
  rwa [reg j hj] at h

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.early_count
