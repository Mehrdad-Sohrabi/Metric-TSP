import Reservations.PathTokenClaim

/-!
# Section 6.4, the allowance for edits at blocked witnesses

Choose one distinct blocked witness in each affected final component.
The excesses of these chosen witnesses, at their actual prices, fit
the allowance of the ordinary children in Lemma 6.2.
-/
noncomputable section
namespace Reservations.Bands.Region.Step
open Reservations.Bands.Residual
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
variable {n : ℕ} {c x : Vec n} {d : Bands c x} (R : d.Region)
    (Y X : Finset (Piece n))

/-- Break component ties by the least city of each candidate. -/
def firstResident (U : Piece n) : ℕ :=
  if h : U.Nonempty then (U.min' h).val else n

theorem least_occupant (D : ↥(hits R Y X)) :
    ∃ U ∈ Y ∩ X, cluster R.graph Y U = D.val ∧ ∀ V ∈ Y ∩ X,
      cluster R.graph Y V = D.val → firstResident U ≤ firstResident V := by
  let K := (Y ∩ X).filter fun V => cluster R.graph Y V = D.val
  have ne : K.Nonempty := by
    obtain ⟨V,hv,eq⟩ := mem_image.mp D.property
    exact ⟨V,mem_filter.mpr ⟨hv,eq⟩⟩
  obtain ⟨U,hu,h⟩ := K.exists_min_image firstResident ne
  exact ⟨U,(mem_filter.mp hu).1,(mem_filter.mp hu).2,
    fun V hv eq => h V (mem_filter.mpr ⟨hv,eq⟩)⟩

def occupant (D : ↥(hits R Y X)) := (least_occupant R Y X D).choose
end Reservations.Bands.Region.Step

namespace Reservations.Grid.PriceFamily.Played
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Region.Step Paths.Global Paths.Graphic Route Residual Tracking
set_option maxHeartbeats 3000000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} (a : Played P W)

def center (R : d.Region) (D : ↥(edited a R)) :=
  occupant R (L.localPlan R).final (a.blocked R) D

theorem center_info (R) (D : ↥(edited a R)) :
    a.center R D ∈ a.blocked R ∧
    cluster R.graph (L.localPlan R).final (a.center R D) = D.val := by
  have h := (least_occupant R (L.localPlan R).final (a.blocked R) D).choose_spec
  exact ⟨(mem_inter.mp h.1).2,h.2.1⟩

def centers (R : d.Region) := (edited a R).attach.image (a.center R)

theorem center_count (R) : (a.centers R).card = (edited a R).card := by
  rw [centers,card_image_iff.mpr,card_attach]
  intro D _ E _ h
  apply Subtype.ext
  rw [← (a.center_info R D).2,h,(a.center_info R E).2]

theorem centers_blocked (R) : a.centers R ⊆ a.blocked R := by
  intro U hu
  obtain ⟨D,_,rfl⟩ := mem_image.mp hu
  exact (a.center_info R D).1

theorem centers_ordinary (R) : a.centers R ⊆ (L.localPlan R).ordinary :=
  fun _ hu => ((a.dirs R).blocked_info _ (a.centers_blocked R hu)).1

theorem center_unique {U V} (hu : U ∈ a.centers R) (hv : V ∈ a.centers R)
    (he : cluster R.graph (L.localPlan R).final U = cluster R.graph (L.localPlan R).final V) :
    U = V := by
  obtain ⟨D,_,rfl⟩ := mem_image.mp hu
  obtain ⟨E,_,rfl⟩ := mem_image.mp hv
  rw [(a.center_info R D).2,(a.center_info R E).2] at he
  exact congrArg (a.center R) (Subtype.ext he)

def editCost := ∑ R, R.price * ∑ U ∈ a.centers R, (cutSum x U-2)

theorem ordinary_excess {U} (hu : U ∈ (L.localPlan R).ordinary) :
    τ*(cutSum x U-2) ≤ (Column.R:ℝ)*Region.Schedule.allowance R U := by
  obtain ⟨h₀,h₁,_⟩ := mem_filter.mp hu
  obtain ⟨hf,_,_,_,hy,_⟩ := mem_filter.mp h₀
  have hh : R.outer U ≤ (Column.theta:ℝ) :=
    ((L.localPlan R).exterior_le_loss hx hf).trans h₁
  have hv : cutSum x U - 2 ≤ (Column.y:ℝ) := hy
  simp only [Region.Schedule.allowance,ite_eq_left hv,ite_eq_left hh]
  have h : τ ≤ (Column.R:ℝ)/(2*(Column.theta:ℝ)) := by
    have h' := (Rat.cast_le (K := ℝ)).mpr Paths.Price.blocked.1
    push_cast at h'
    exact h'
  exact (mul_le_mul_of_nonneg_right h (R.child_excess hx ((L.localPlan R).final_sub hf))).trans_eq
    (by ring)

theorem edit_cap : τ*a.editCost ≤ ordinaryPay L := by
  rw [editCost,ordinaryPay,mul_sum,mul_sum]
  refine sum_le_sum fun R _ => ?_
  rw [mul_left_comm,mul_left_comm (Column.R:ℝ),mul_sum (a := τ),mul_sum (a := (Column.R:ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  have hs := a.centers_ordinary R
  refine (sum_le_sum (fun _ hu => ordinary_excess (hs hu))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg hs fun U hu _ =>
    mul_nonneg r_pos.le ((L.localPlan R).allowance_nn hx ((L.localPlan R).ordinary_final hu))

end Reservations.Grid.PriceFamily.Played
#print axioms Reservations.Grid.PriceFamily.Played.edit_cap
