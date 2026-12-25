import Reservations.ParentSum

/-! # The exact budget at positive-price merges -/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP.Price
set_option maxHeartbeats 2300000
variable {n : ℕ} {c x : Vec n} {d : Bands c x}


open Column
variable {U : Piece n}

theorem positive_birth (hc : IsMetric c) (hm : U ∈ members c) (hb : 0 < birth hc d.u U) :
    ∃ P : Bands.Region d, P.P = U := by
  have hu := (member_info hm).2
  have hs := prices_nn hc (shift_ok d) hm
  have hp : basePrice d.u (start hc U) < basePrice d.u (last c U) := by
    by_contra bad
    simp [birth,bad] at hb
  have eq : birth hc d.u U = basePrice d.u (start hc U) := by simp [birth,hp]
  have hh : 0 < start hc U :=
    (hb.trans_eq eq).trans_le (base_bounds (shift_ok d) (bounds hc hm).1).1
  obtain ⟨j,ej,_,_⟩ := predecessor hh (shift_ok d)
  have he : birth hc d.u U = d.s j := by rw [eq,basePrice,ej,Bands.s,Bands.factor,mul_comm]
  have hup : d.Cell (j+1) U := by
    refine (shifted_cell hc d hu).mpr ⟨hm,?_,?_⟩
    · rw [he,Bands.succ,Bands.factor]
      exact lt_mul_of_one_lt_left (d.positive j) mu_gt
    rw [Bands.succ,Bands.factor,← he]
    have g := hs.2.2.1
    rw [skipped,le_div_iff₀ (show 0 < (rho:ℝ) by norm_num [rho]),zero_mul] at g
    exact sub_nonneg.mp g
  obtain ⟨v,hv⟩ := hup.nonempty
  let C := (edgeGraph (d.F j)).connectedComponentMk v
  have hC : d.Cell j (compVerts C) := ⟨C,rfl⟩
  have sub := hC.mono hup (by omega) (mem_compVerts.mpr rfl) hv
  have strict : compVerts C ⊂ U := by
    refine ⟨sub,fun le => ?_⟩
    have hn : d.Cell j U := (Subset.antisymm sub le) ▸ hC
    exact ((shifted_cell hc d hu).mp hn).2.1.ne he
  exact ⟨⟨j,U,hup,⟨compVerts C,hC,strict⟩⟩,rfl⟩

theorem sum_birth (hc : IsMetric c) (d : Bands c x) (f : Piece n → ℝ) (ht : f univ = 0) :
    (∑ U ∈ members c, birth hc d.u U * f U) = ∑ R : d.Region, R.price * f R.P := by
  let D := univ.filter (fun R : d.Region => R.P ≠ univ)
  have hi : (D.image Bands.Region.P) ⊆ members c := by
    intro U hu
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hu
    exact (region_birth hc P (mem_filter.mp hp).2).1
  rw [← sum_subset hi (fun U hu h => ?_),sum_image Bands.Region.P_injective.injOn]
  · refine Eq.trans (sum_congr rfl (g := fun R : d.Region => R.price * f R.P) ?_)
      (sum_subset (subset_univ D) ?_)
    · intro P hp
      rw [(region_birth hc P (mem_filter.mp hp).2).2]
    intro P _ hp
    have he : P.P = univ := by simpa [D] using hp
    rw [he,ht,mul_zero]
  have hb : birth hc d.u U = 0 := by
    refine le_antisymm (le_of_not_gt fun h' => h ?_) (prices_nn hc (shift_ok d) hu).2.1
    obtain ⟨R,rfl⟩ := positive_birth hc hu h'
    exact mem_image.mpr ⟨R,mem_filter.mpr ⟨mem_univ _,(member_info hu).2⟩,rfl⟩
  rw [hb,zero_mul]

theorem tree_balance (hc : IsMetric c) (d : Bands c x) (h k : Piece n → ℝ) (ht : h univ = 0) :
    (∑ U ∈ members c, arrival hc d.u U * k U) =
    (∑ R : d.Region, R.price * ((mu:ℝ)*h R.P - ∑ U ∈ R.children, (h U - k U))) +
    ∑ U ∈ members c, (rho:ℝ)*skipped hc d.u U * h U := by
  have first : (∑ R : d.Region, R.price * ((mu:ℝ)*h R.P - ∑ U ∈ R.children, (h U - k U))) =
      (mu:ℝ)*(∑ U ∈ members c, birth hc d.u U * h U) -
      ∑ U ∈ members c, arrival hc d.u U * (h U - k U) := by
    rw [sum_birth hc d h ht,← sum_children hc d (fun U => h U - k U),mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun R _ => ?_
    rw [← mul_sum]
    ring
  rw [first,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  rw [skipped,mul_div_cancel₀ _ (show (rho:ℝ) ≠ 0 by norm_num [rho])]
  ring

end Reservations.Grid
