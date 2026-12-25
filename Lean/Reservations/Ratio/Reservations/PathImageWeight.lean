import Reservations.PathImages

/-!
# Isolating the zero-contribution images in (R1)
An exceptional image can only arise from a single selected component
with exactly two uncounted terminals and no surviving extra isolate.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical
set_option maxHeartbeats 1700000

variable {V : Type*} [DecidableEq V] {G H A S T : SimpleGraph V}
  {J U K C : Finset V} {u : V}

def surviving (S T : SimpleGraph V) (J U : Finset V) :=
  unabsorbed S J U \ unabsorbed T J U

def weight (A S T : SimpleGraph V) (J U K : Finset V) :=
  (∑ C ∈ inside A J U K, ((C ∩ U).card:ℤ)) - (inside A J U K).card +
    (K ∩ surviving S T J U).card - 1

def smallImage (A S T : SimpleGraph V) (J U K : Finset V) :=
  (K ∩ surviving S T J U).card = 0 ∧
    ∃ C, inside A J U K = {C} ∧ (C ∩ U).card = 2

namespace Layer
variable (g : Layer G H A S T J U)
include g

theorem local_weight (hu : 2 ≤ U.card) (hk : K ∈ selected T J U) :
    1 ≤ weight A S T J U K ∨ (weight A S T J U K = 0 ∧ smallImage A S T J U K) := by
  have h := inside_nonempty g.direct hk
  have h₂ := sum_le_sum (s := inside A J U K) (fun C hC =>
    selected_exits g.core g.kept (mem_selected.mp (mem_filter.mp hC).1).1 g.sub hu
      (mem_selected.mp (mem_filter.mp hC).1).2)
  rw [sum_const,smul_eq_mul,mul_comm] at h₂
  have hh : 2*((inside A J U K).card:ℤ) ≤
      ∑ C ∈ inside A J U K, ((C ∩ U).card:ℤ) := by exact_mod_cast h₂
  unfold weight
  by_cases hw : 1 ≤ (∑ C ∈ inside A J U K, ((C ∩ U).card:ℤ)) - (inside A J U K).card +
      (K ∩ surviving S T J U).card - 1
  · exact .inl hw
  have h₁ : (inside A J U K).card = 1 := by omega
  have h₀ : (K ∩ surviving S T J U).card = 0 := by omega
  obtain ⟨C,hC⟩ := card_eq_one.mp h₁
  refine .inr ⟨by omega,h₀,C,hC,?_⟩
  rw [hC,sum_singleton,card_singleton] at hh hw
  omega

theorem sum_weight :
    (∑ K ∈ selected T J U, weight A S T J U K) =
    componentRank H A J+componentRank S T J-2*((selected H J U).card:ℤ)+
      ((U.card:ℤ)-(unabsorbed H J U).card) := by
  have hs : surviving S T J U ⊆ taken T J U :=
    sdiff_subset_sdiff (filter_subset _ _) Subset.rfl
  have hh := card_sdiff_add_card_eq_card (show unabsorbed T J U ⊆ unabsorbed S J U
    from unabsorbed_subset g.star)
  unfold weight
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_inside_terms g.direct g.sub,
    sum_inside_count g.direct,sum_captured g.sub hs,sum_const,nsmul_eq_mul,mul_one,g.first,g.second]
  unfold surviving
  omega

end Layer
end Reservations.Bands.Residual
