import Reservations.CloudDensitySolid

/-! # The density and spanning forest comparison of §6.7

One bridgeless subset suffices. The subset maximizes net pressure
among all subsets of the labelled strings. -/
noncomputable section
namespace Reservations.Paths.Density
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Graphic Column Paths.Price
set_option maxHeartbeats 2500000

variable {m : ℕ} {H E : Labels m} {D M X : Vec m}

/-- The rank-three case excludes the four-cycle. -/
def Large (H E : Labels m) :=
  4 ≤ rank H E ∨ (rank H E = 3 ∧ 5 ≤ E.card ∧ Loopless H E ∧ Bridgeless H E)

theorem fractional_cover (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E)
    (hl : Large H E) (h : Charges E D M X) (hn : ∀ e ∈ E, 0 ≤ D e) :
    ∃ A ⊆ E, Bridgeless H A ∧ ∃ p, Base E (rank H) p ∧
    2*(f:ℝ)*((E.card:ℝ)-rank H E) ≤ (ae:ℝ)*(rank H E-1) +
      (w₀:ℝ)*pressure (rank H) D A + (qE:ℝ)*(∑ e ∈ E, X e) + ∑ e ∈ E, (1-p e)*M e := by
  obtain ⟨A,ha,hb,hp⟩ := solid_max hf hd hn
  refine ⟨A,ha,hb,?_⟩
  have np : 0 ≤ pressure (rank H) D A := by
    simpa [pressure,rank] using hp ∅ (empty_subset E)
  have lim := mul_le_mul_of_nonneg_right (base_bound 0) np
  have na : 0 ≤ (ae:ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ ae)
  rcases hl with hl|⟨hr,hc,h₁,h₂⟩
  · obtain ⟨p,base,cost⟩ := decomposition (graphic_bounds hf hd) le_rfl zero_le_one le_rfl h
      (C:=3*(ae:ℝ)/4) (fun _ u _ => step u) hp
    refine ⟨p,base,?_⟩
    unfold bill at cost
    rw [sum_add_distrib,← mul_sum] at cost
    linarith only [cost,lim,mul_le_mul_of_nonneg_left hl na]
  obtain ⟨p,base,cost⟩ := decomposition (rank_three_bounds hf hd hr hc h₁ h₂)
    le_rfl zero_le_one (by norm_num) h (C:=2*(ae:ℝ)/3) (fun _ => short_step) hp
  refine ⟨p,base,?_⟩
  unfold bill at cost
  rw [sum_add_distrib,← mul_sum,hr] at cost
  rw [hr]
  linarith only [cost,lim]

theorem graphic_cover (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E)
    (hl : Large H E) (h : Charges E D M X) (hn : ∀ e ∈ E, 0 ≤ D e) :
    ∃ A ⊆ E, Bridgeless H A ∧ ∃ T, Forest T (H ∪ E) ∧ spans T H ∧
    2*(f:ℝ)*((E.card:ℝ)-rank H E) ≤ (ae:ℝ)*(rank H E-1) +
      (w₀:ℝ)*pressure (rank H) D A + (qE:ℝ)*(∑ e ∈ E, X e) + ∑ e ∈ E \ T, M e := by
  obtain ⟨A,ha,hb,p,base,cost⟩ := fractional_cover hf hd hl h hn
  obtain ⟨T,ht,hs,he⟩ := fractional_exchange hf hd M p base.rank_le base.full
  exact ⟨A,ha,hb,T,ht,hs,cost.trans (add_le_add le_rfl he)⟩

end Reservations.Paths.Density
#print axioms Reservations.Paths.Density.fractional_cover
#print axioms Reservations.Paths.Density.graphic_cover
