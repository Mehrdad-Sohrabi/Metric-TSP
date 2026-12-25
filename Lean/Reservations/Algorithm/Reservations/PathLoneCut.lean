import Reservations.PathLoneSegment

/-!
# Both cuts of the last-neighbour segment
The isolate is outside both cuts, and no open-segment vertex has a
neighbour beyond the two named endpoints. The intervening losses are
charged once.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3100000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card}

namespace Lone
variable (b : q.Lone H T J C W U X)
include b

theorem segment_mass (hx : x ∈ subtourLP n) (s : q.SegmentEnd J U X W Z I) :
    (∑ V ∈ I, q.bond q.F U V) + q.bond q.F U Z ≤
      1+(cutSum x U-2)+(cutSum x Z-2)/2 + ∑ V ∈ I, q.loss V := by
  have hj := q.blocks.sub J (mem_filter.mp b.L.triad.rel.1).1
  have hu := (mem_inter.mp b.owner).1
  have hw := hj (mem_sdiff.mp b.isolate).1
  have hwU : W ≠ U := fun h => (mem_sdiff.mp b.isolate).2 (h.symm ▸ (mem_inter.mp b.owner).2)
  have hu' : U ∉ insert Z I := fun h => (mem_insert.mp h).elim s.different s.left
  have hz' : Z ∉ insert U I := fun h => (mem_insert.mp h).elim s.different.symm s.right
  have hf : insert U (insert Z I) ⊆ q.final :=
    (insert_subset hu (insert_subset s.tip (s.inside.trans inter_subset_left))).trans hj
  have eq (V) (hv : V ∈ I) : q.exposureAt I V =
      q.loss V + q.bond q.F U V + q.bond q.F Z V := by
    have he := q.exposure_closed hf (mem_insert_of_mem (mem_insert_of_mem hv)) (s.closed V hv)
    rw [exposureAt,sum_insert hu',sum_insert s.right,
      q.bond_rev q.F V U,q.bond_rev q.F V Z] at he
    rw [exposureAt]
    linarith only [he]
  have h₀ : q.edgeExposure I =
      (∑ V ∈ I, q.loss V) + (∑ V ∈ I, q.bond q.F U V) +
      ∑ V ∈ I, q.bond q.F Z V := by
    rw [edgeExposure,sum_congr rfl eq,sum_add_distrib,sum_add_distrib]
  have hv : insert U I ⊆ q.final :=
    (insert_subset hu (s.inside.trans inter_subset_left)).trans hj
  have h₁ := q.exposure_two hx hv (insert_nonempty _ _) (fun h =>
    (mem_insert.mp (h hw)).elim hwU s.pole)
  have h₂ := q.exposure_two hx hf (insert_nonempty _ _) (fun h =>
    (mem_insert.mp (h hw)).elim hwU (fun h' => (mem_insert.mp h').elim s.apart.symm s.pole))
  rw [q.bond_ins s.left] at h₁
  rw [q.bond_ins hu',q.bond_ins s.right,sum_insert s.right] at h₂
  linarith only [h₀,h₁,h₂]

theorem owner_mass (hx : x ∈ subtourLP n) (s : q.SegmentEnd J U X W Z I) :
    q.reception q.F U ≤ pairSum x U X + q.bond q.F U W + q.bond q.F U Z +
      ∑ V ∈ I, q.bond q.F U V := by
  let K := insert X (insert W (insert Z I))
  have hj := q.blocks.sub J (mem_filter.mp b.L.triad.rel.1).1
  have hf : K ⊆ q.final :=
    (insert_subset (mem_usable.mp b.usable_link).1 (insert_subset (mem_sdiff.mp b.isolate).1
      (insert_subset s.tip (s.inside.trans inter_subset_left)))).trans hj
  have h : (∑ V ∈ K, q.bond q.F U V) = q.reception q.F U := by
    refine sum_subset hf fun V hv hn => ?_
    exact ite_eq_right (fun ha => hn (s.hits (mem_filter.mpr ⟨hv,q.indexed_le Subset.rfl ha⟩)))
  have hh (D : Finset (Piece n)) (V) : (∑ A ∈ insert V D, q.bond q.F U A) ≤
      q.bond q.F U V + ∑ A ∈ D, q.bond q.F U A := by
    by_cases hv : V ∈ D
    · rw [insert_eq_of_mem hv]
      exact le_add_of_nonneg_left (q.bond_nn hx ..)
    exact (sum_insert hv).le
  unfold K at h
  linarith only [h,hh (insert W (insert Z I)) X,hh (insert Z I) W,hh I Z,q.bond_le hx q.F U X]

theorem lone_face (hx : x ∈ subtourLP n) (s : q.SegmentEnd J U X W Z I) :
    face x U X ≤ q.hardLoss J + (q.bond q.F U W + (cutSum x Z - 2)/2) := by
  have hU := mem_inter.mp b.owner
  have hj := q.blocks.sub J (mem_filter.mp b.L.triad.rel.1).1
  have he := (q.reception_full U).resolve_right (not_not.mpr (hj hU.1))
  have hh : q.loss U + ∑ V ∈ I, q.loss V ≤ q.hardLoss J := by
    rw [q.hard_eq b.L.triad.rel,blockLosses,← sum_insert s.left]
    exact sum_le_sum_of_subset_of_nonneg (insert_subset b.owner s.inside)
      fun _ h _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp h).2)
  rw [face,sub_le_comm]
  refine le_min ?_ ?_
  · linarith only [q.hard_nn hx J,q.bond_nn hx q.F U W,R.child_excess hx (q.final_sub (hj s.tip))]
  linarith only [he,hh,b.owner_mass hx s,b.segment_mass hx s]

end Lone
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Lone.lone_face
