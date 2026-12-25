import Reservations.Advance

/-!
# Exact finite height partition for the seven-position score

The upper endpoint convention includes a child at its precise cutoff.
We integrate only up to the largest positive cutoff since the integrand
vanishes thereafter. Repeated heights count just once.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {c x : Vec n}
    {P U : Shore n}

theorem widths_exist (S : Finset ℝ) (hs : ∀ t ∈ S, 0 < t) :
    ∃ w : ℝ → ℝ, (∀ t, 0 ≤ w t) ∧
      ∀ y ∈ S, (∑ t ∈ S, if t ≤ y then w t else 0) = y := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | insert z S hz ih =>
    have hn : z ∉ S := fun h => (lt_irrefl z) (hz z h)
    have hz0 : 0 < z := hs z (mem_insert_self ..)
    obtain ⟨w,hw,he⟩ := ih (fun t ht => hs t (mem_insert_of_mem ht))
    have hsum : ∑ t ∈ S, w t ≤ z := by
      rcases S.eq_empty_or_nonempty with rfl|h
      · simpa using hz0.le
      · have hm := S.max'_mem h
        have eq : ∑ t ∈ S, w t = S.max' h := by
          convert he _ hm using 1
          exact sum_congr rfl fun t ht => (ite_eq_left (S.le_max' t ht)).symm
        exact eq.trans_le (hz _ hm).le
    let w' := fun t => if t = z then z - ∑ a ∈ S, w a else w t
    have hpos (t) : 0 ≤ w' t := by
      unfold w'; split; exact sub_nonneg.mpr hsum; exact hw t
    refine ⟨w',hpos,fun y hy => ?_⟩
    rw [sum_insert hn]
    have same : (∑ t ∈ S, if t ≤ y then w' t else 0) =
        ∑ t ∈ S, if t ≤ y then w t else 0 :=
      sum_congr rfl fun t ht => by simp [w',(hz t ht).ne]
    rw [same]
    rcases mem_insert.mp hy with rfl|hy
    · have eq : (∑ t ∈ S, if t ≤ y then w t else 0) = ∑ t ∈ S,w t :=
        sum_congr rfl fun t ht => ite_eq_left (hz t ht).le
      simp [eq,w']
    · simp [not_le_of_gt (hz y hy),he y hy]

namespace Lottery
variable (d : Lottery G W P U c x)

theorem unitValue_nonneg : 0 ≤ d.unitValue :=
  mul_nonneg (add_nonneg d.base
    (le_min d.t.premium_nonneg (mul_nonneg d.base d.extra))) d.valid

theorem A_nonneg : 0 ≤ d.A := by
  rw [A,← d.draw.avg_const 0]
  refine d.draw.avg_mono fun w => ?_
  unfold initial
  split
  · exact add_nonneg d.unitValue_nonneg (by cases w <;> simp [bonus])
  · exact le_max_left _ _

theorem B_nonneg : 0 ≤ d.B := by
  rw [B,← d.draw.avg_const 0]
  refine d.draw.avg_mono fun w => ?_
  unfold reduced
  split
  · exact d.unitValue_nonneg
  · cases w <;> simp [bonus]

end Lottery

namespace Potential

def levels (C : Shore n → Finset (Shore n)) (A B : Shore n → Shore n → ℝ)
    (P : Shore n) := ((C P).image (A P) ∪ (C P).image (B P)).filter (0 < ·)

theorem levels_positive (C : Shore n → Finset (Shore n)) (A B : Shore n → Shore n → ℝ)
    (P : Shore n) : ∀ t ∈ levels C A B P, 0 < t :=
  fun _ ht => (mem_filter.mp ht).2

def canonical (C : Shore n → Finset (Shore n)) (A B : Shore n → Shore n → ℝ)
    (r : Shore n → Shore n → Shore n → ℝ)
    (hprob : ∀ Q U P, 0 ≤ r Q U P ∧ r Q U P ≤ 1)
    (ha : ∀ Q U P, ¬ Q ⊂ P → r Q U P = 0) : Potential n where
  A := A
  B := B
  rate := r
  prob := hprob
  ancestor := ha
  heights := levels C A B
  width := fun P => (widths_exist _ (levels_positive C A B P)).choose
  positive := levels_positive C A B
  nonneg := fun P => (widths_exist _ (levels_positive C A B P)).choose_spec.1

theorem canonical_measured (C : Shore n → Finset (Shore n)) (A B : Shore n → Shore n → ℝ)
    (r : Shore n → Shore n → Shore n → ℝ)
    (hprob : ∀ Q U P, 0 ≤ r Q U P ∧ r Q U P ≤ 1)
    (ha : ∀ Q U P, ¬ Q ⊂ P → r Q U P = 0) {y : ℝ}
    (hy : 0 ≤ y) (hm : y ∈ (C P).image (A P) ∪ (C P).image (B P)) :
    (canonical C A B r hprob ha).measured P y := by
  rcases hy.eq_or_lt with hz|hz
  · subst y; exact measured_zero _ _
  · exact ((widths_exist _ (levels_positive C A B P)).choose_spec.2 y
      (mem_filter.mpr ⟨hm,hz⟩)).le

end Potential
end Reservations.Exterior.Exchange
