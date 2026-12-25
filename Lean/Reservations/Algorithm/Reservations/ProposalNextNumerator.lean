import Reservations.ProposalNextMarginal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Paying the heavy set with the regional increment

The exact test controls the amount left over after applying the
incoming saving, the unused capacity, and the outside-candidate mass.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.HighGrid
open Access Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 6900

variable {U : Type*} {m e d : ℝ} {S T : Finset U} {b μ : U → ℝ}

theorem saving_le (hm : m ≤ 0.7115) (hd : 0 ≤ d)
    (hn : ∀ v ∈ S, 0 ≤ μ v) (hu : ∀ v ∈ S, μ v ≤ b v) (sub : T ⊆ S)
    (ht : ∀ v ∈ T, heavyCut m ≤ b v) (hl : ∀ v ∈ S \ T, b v ≤ heavyCut m)
    (total : d + ((∑ v ∈ S \ T, b v) + (∑ v ∈ T, b v)) = 2+e)
    (decrease : debit S b μ ≤ e/2) :
    saving T.card m e (∑ v ∈ T, b v) ≤ numerator S b μ + gap m * d := by
  refine max_le (add_nonneg (numerator_nn _ hn) (mul_nonneg (gap_pos hm).le hd)) ?_
  rw [part]
  have h := cap_lower hm hn hu sub ht hl
  have hh := mul_le_mul_of_nonneg_left decrease (gap_pos hm).le
  have he := congrArg (fun r => gap m*r) total
  unfold gap at h hh he ⊢
  linarith only [h,hh,he]

theorem weight_cap (hm : m ≤ 0.7115) (e : ℝ) :
    weight m e * gap m ≤ 1 :=
  (le_div_iff₀ (gap_pos hm)).mp (min_le_left _ _)

theorem weighted_bound (hm₀ : 0 ≤ m) (hm : m ≤ 0.7115) (hd : 0 ≤ d)
    (he₀ : 0.4 ≤ e) (he : e ≤ 2) (hn : ∀ v ∈ S, 0 ≤ μ v)
    (hu : ∀ v ∈ S, μ v ≤ b v) (sub : T ⊆ S)
    (ht : ∀ v ∈ T, heavyCut m ≤ b v) (hl : ∀ v ∈ S \ T, b v ≤ heavyCut m)
    (total : d + ((∑ v ∈ S \ T, b v) + (∑ v ∈ T, b v)) = 2+e)
    (decrease : debit S b μ ≤ e/2) (hk : T.card ≤ 19)
    (hc : (∑ v ∈ T, b v) ≤ min ((T.card:ℝ)*m)
      (m + (1+e)*(1-1/(T.card:ℝ)))) :
    Child.localRebate e ≤ m + d + weight m e * numerator S b μ := by
  have hcap : (∑ v ∈ T, b v) ≤ upper T.card (den T.card) m e := by
    rcases T.eq_empty_or_nonempty with h|h
    · rw [h,card_empty,den,upper,sum_empty]
      norm_num [hm₀]
    have h' : den T.card = T.card := max_eq_right (by exact_mod_cast h.card_pos)
    rw [h',Int.cast_natCast]
    exact hc
  have h₁ := high_bound hk hm₀ hm he₀ he hcap
  have h₂ := mul_le_mul_of_nonneg_left
    (saving_le hm hd hn hu sub ht hl total decrease) (weight_nn hm he₀ he)
  have h₃ := mul_le_mul_of_nonneg_right (weight_cap hm e) hd
  linarith only [h₁,h₂,h₃]

end Reservations.Laminar.HeadSite.HighGrid
#print axioms Reservations.Laminar.HeadSite.HighGrid.weighted_bound
