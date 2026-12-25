import Reservations.PathImageWeight

/-!
# The image inequality and (R1)
Only images with one selected source, two uncounted exits and no
surviving isolate require the small geometric case.
-/
noncomputable section
namespace Reservations.Bands.Residual.Layer
open Finset Classical
set_option maxHeartbeats 1900000

variable {V : Type*} [DecidableEq V] {G H A S T : SimpleGraph V}
  {J U K : Finset V} (g : Layer G H A S T J U)
include g

theorem image_bound (hu : 2 ≤ U.card) (excess : Finset V → ℤ)
    (hn : ∀ K ∈ selected T J U, 0 ≤ excess K)
    (hsmall : ∀ K ∈ selected T J U, smallImage A S T J U K →
      3 ≤ ((inside H J U K).card:ℤ)+excess K+(K ∩ taken H J U).card) :
    let n := ((selected H J U).card:ℤ)
    let j := (U.card:ℤ)-(unabsorbed H J U).card
    let w := componentRank H A J+componentRank S T J-2*n+j
    3*((selected T J U).card:ℤ) ≤ n+(∑ K ∈ selected T J U, excess K)+j+2*w := by
  have he : ∀ K ∈ selected T J U, (3:ℤ) ≤
      ((inside H J U K).card:ℤ)+excess K+(K ∩ taken H J U).card+2*weight A S T J U K := by
    intro K hk
    rcases g.local_weight hu hk with h|⟨h,hs⟩
    · have hi := inside_nonempty (g.base.trans g.direct) hk
      have hh := hn K hk
      omega
    have h' := hsmall K hk hs
    omega
  have hsub : taken H J U ⊆ taken T J U :=
    sdiff_subset_sdiff Subset.rfl (unabsorbed_subset (g.base.trans g.direct))
  have hh : ((taken H J U).card:ℤ) = (U.card:ℤ)-(unabsorbed H J U).card := by
    apply eq_sub_of_add_eq
    exact_mod_cast card_sdiff_add_card_eq_card
      (show unabsorbed H J U ⊆ U from filter_subset _ _)
  have hs := sum_le_sum he
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,g.sum_weight,
    sum_inside_count (g.base.trans g.direct),sum_captured g.sub hsub,hh,mul_comm _ (3:ℤ)] at hs
  exact hs

theorem ranks (hu : 2 ≤ U.card) (excess : Finset V → ℤ)
    (hn : ∀ K ∈ selected T J U, 0 ≤ excess K)
    (hsmall : ∀ K ∈ selected T J U, smallImage A S T J U K →
      3 ≤ ((inside H J U K).card:ℤ)+excess K+(K ∩ taken H J U).card) :
    let n := ((selected H J U).card:ℤ)
    let j := (U.card:ℤ)-(unabsorbed H J U).card
    let a := ∑ K ∈ selected T J U, excess K
    let w := componentRank H A J+componentRank S T J-2*n+j
    0 ≤ w ∧ 2*n-a-j ≤ 3*componentRank S T J+2*w :=
  g.second_R1 hu _ (g.image_bound hu excess hn hsmall)

end Reservations.Bands.Residual.Layer
