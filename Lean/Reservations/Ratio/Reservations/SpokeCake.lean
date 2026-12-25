import Reservations.SpokeSchedule

/-! # The actual integral of the spoke weights, degrees and exchanges -/
noncomputable section
namespace Reservations.Spokes
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1600000
variable {ι κ : Type*} {k : ℕ} {h : ℝ} {G : Finset ℝ} {w : ℝ → ℝ}

theorem low_total (hh : (∑ t ∈ G, w t) = h)
    (hg : ∀ t ∈ G, t ≤ h)
    (hs : ∀ s ∈ G, (∑ t ∈ G, if t ≤ s then w t else 0) = s)
    (A : Finset ι) (f p : ι → ℝ) (hp : ∀ i ∈ A, min h (p i) ∈ G) :
    (∑ t ∈ G, w t * ∑ i ∈ A, lowWeight f p t i) = ∑ i ∈ A, (h-min h (p i))*f i := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have eq : (∑ t ∈ G, if p i < t then w t else 0) = h-min h (p i) := by
    have e := congrArg (fun z => (∑ t ∈ G, w t) - z) (hs _ (hp i hi))
    rw [← sum_sub_distrib,hh] at e
    refine Eq.trans ?_ e
    apply sum_congr rfl
    intro t ht
    simp only [le_min_iff,hg t ht,true_and]
    rcases lt_or_ge (p i) t with a|a
    · simp [a,a.not_ge]
    simp [a,a.not_gt]
  rw [← eq,sum_mul]
  exact sum_congr rfl fun t _ => by unfold lowWeight; split <;> simp

namespace Network
variable (N : Network ι κ k h)

def levels := insert h ((N.contacts.image (fun i => min h (N.premium i))) ∪ univ.image N.time)

theorem levels_bound (t : ℝ) (ht : t ∈ N.levels) : 0 ≤ t ∧ t ≤ h := by
  rcases mem_insert.mp ht with rfl|ht
  · exact ⟨N.width,le_rfl⟩
  rcases mem_union.mp ht with hp|hs
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact ⟨le_min N.width (N.nonnegative i hi),min_le_left _ _⟩
  obtain ⟨j,_,rfl⟩ := mem_image.mp hs
  exact ⟨N.start j,(N.stop j).le⟩

def useful := ∑ i ∈ N.contacts, (h-min h (N.premium i))*N.v i
def lost := ∑ K ∈ N.pieces, N.loss K
def needed := (N.useful - h*N.lost)/0.734
def room := ∑ i ∈ N.forest, (h-N.premium i)
def bonus := ∑ j, (2-0.734)*(h-N.time j)/0.734

theorem schedule_bound (hs : N.Timely) (hc : N.Bounded) :
    N.needed ≤ N.room + N.bonus := by
  obtain ⟨w,hw,hg⟩ := finite_layers N.levels (fun s hm => (N.levels_bound s hm).1)
  have le : ∀ t ∈ N.levels, t ≤ h := fun t hm => (N.levels_bound t hm).2
  have hh : (∑ t ∈ N.levels, w t) = h := by
    have h0 := hg h (mem_insert_self _ _)
    exact Eq.trans (sum_congr rfl fun t ht => (ite_eq_left (le _ ht)).symm) h0
  have prices (i) (hi : i ∈ N.contacts) : min h (N.premium i) ∈ N.levels :=
    mem_insert_of_mem (mem_union.mpr (.inl (mem_image_of_mem _ hi)))
  have times (j) (_ : j ∈ univ) : min h (N.time j) ∈ N.levels := by
    rw [min_eq_right (N.stop j).le]
    exact mem_insert_of_mem (mem_union.mpr (.inr (mem_image_of_mem _ (mem_univ _))))
  have hl := sum_le_sum fun t ht =>
    mul_le_mul_of_nonneg_left (N.at_level hs hc (le _ ht)) (hw _ ht)
  have e : (∑ t ∈ N.levels, w t * ∑ i ∈ N.forest, lowWeight (fun _ => 1) N.premium t i) =
      N.room := by
    rw [low_total hh le hg _ _ _ (fun i hi => prices _ (N.among hi))]
    unfold room; exact sum_congr rfl fun i hi => by rw [min_eq_right (N.low i hi).le,mul_one]
  have r : (∑ t ∈ N.levels, w t * ∑ j, lowWeight (fun _ => 1) N.time t j) =
      ∑ j, (h-N.time j) := by
    rw [low_total hh le hg _ _ _ times]
    exact sum_congr rfl fun j _ => by rw [min_eq_right (N.stop j).le,mul_one]
  simp only [mul_add,sum_add_distrib] at hl
  simp_rw [mul_left_comm (w _) (0.734:ℝ),mul_left_comm (w _) (2-0.734:ℝ)] at hl
  rw [← mul_sum,← mul_sum,← sum_mul,hh,e,r,low_total hh le hg _ _ _ prices] at hl
  unfold needed useful lost bonus
  rw [← sum_div,← mul_sum]
  linear_combination (500/367)*hl

end Network
end Reservations.Spokes
