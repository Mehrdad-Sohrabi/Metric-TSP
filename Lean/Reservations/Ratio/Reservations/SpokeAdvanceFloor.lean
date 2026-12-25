import Reservations.SpokeAdvanceUnchanged

/-! Add the entire unchanged-cell excess on an arbitrary finite
refinement of the price grid used for the spoke layer integral. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 2000000
set_option maxRecDepth 9200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
namespace Persistence
variable {U V K : Piece n} {A B : Finset (Piece n)} {O Q : Piece n → Labels n}
  {hc : IsMetric c}
variable {S : Finset ℝ} {w : ℝ → ℝ}
open Grid Column

theorem refined_clear (L : d.Schedules hx) (hc : IsMetric c)
    (sub : L.complete hc ⊆ S)
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s)
    (f : Piece n → ℝ) :
    (∑ t ∈ S, w t * ∑ U ∈ unchanged d hc t, f U) =
      (ds:ℝ) * ∑ U ∈ Grid.members c, skipped hc d.u U * f U := by
  simp only [unchanged,sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun U hu => ?_
  have hl : (mu:ℝ)*birth hc d.u U ∈ S :=
    sub (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hu)))
  have hr : arrival hc d.u U ∈ S :=
    sub (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hu)))
  have le : (mu:ℝ)*birth hc d.u U ≤ arrival hc d.u U := by
    have H := (prices_nn hc (shift_ok d) hu).2.2.1
    have r : 0 < (rho:ℝ) := by norm_num [rho]
    rw [skipped,le_div_iff₀ r,zero_mul] at H
    exact sub_nonneg.mp H
  rw [← mul_assoc,← elapsed d hc hu,← d.layer_interval hs hl hr le,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  split <;> simp

theorem integrated_regular (L : d.Schedules hx) (hc : IsMetric c)
    (sub : L.complete hc ⊆ S)
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s) :
    (∑ t ∈ S, w t * regular d hc t) = Grid.floorPrice L hc := by
  simp only [regular,Grid.floorPrice,skippedExcess,← mul_div_assoc,← sum_div]
  apply congrArg (· / (2:ℝ))
  exact refined_clear L hc sub hs (Grid.excess x)

theorem simultaneous (W : Realized L T) (hc : IsMetric c)
    (hT : Bands.Greedy L.priorityKey T) {f : ℝ → ℝ} {z : ℝ}
    (C : Covers L T hc f) (raw : Finset ℝ) (nn : ∀ t ∈ raw, 0 ≤ t)
    (total : ∀ {S : Finset ℝ} {w : ℝ → ℝ}, raw ⊆ S →
      (∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s) →
      (∑ t ∈ S, w t * f t) = z) :
    z + Grid.floorPrice L hc ≤ priceSlack W := by
  let S := raw ∪ L.complete hc
  have nns : ∀ t ∈ S, 0 ≤ t := fun t ht => (mem_union.mp ht).elim (nn t) (L.complete_nn hc t)
  have sub : L.complete hc ⊆ S := subset_union_right
  have points : L.points ⊆ S := subset_union_left.trans sub
  obtain ⟨w,hw,h0,hs⟩ := d.weights S nns
  have paid := W.integrated_pieces (credit := fun t => regular d hc t + f t)
    points hw h0 hs (fun t _ ht => both hT C ht) hT
  simp only [mul_add,sum_add_distrib] at paid
  rw [integrated_regular L hc sub hs,total subset_union_left hs] at paid
  unfold priceSlack
  linarith only [paid]

open Spokes.Windows
variable (D : WindowFamily L T)

def Regional : Prop := ∀ j ∈ D.levels, ∀ K ∈ D.pieces j,
  Located L j (ceiling d j (D.h j)) K

theorem window_cover (hc : IsMetric c) (h : Regional D) : Covers L T hc D.atPrice := by
  intro t _
  by_cases active : ∃ j ∈ D.levels, d.s j < t ∧ t ≤ ceiling d j (D.h j)
  · obtain ⟨j,hj,u⟩ := active
    refine ⟨D.pieces j,D.old j,D.valid j hj t u.1 u.2, le_of_eq ?_,?_⟩
    · unfold WindowFamily.atPrice
      rw [sum_eq_single_of_mem j hj, ite_eq_left u]
      intro k hk hne
      exact ite_eq_right fun v => hne (D.no_overlap k j hk hj t v u)
    have top : Band d j (ceiling d j (D.h j)) :=
      ⟨u.1.trans_le u.2,(inside_band d j (D.widths _ hj).2).le⟩
    exact fun _ hu _ hK => separated ⟨u.1,u.2.trans top.2⟩ top hu (h j hj _ hK)
  refine ⟨∅,fun _ => ∅, by constructor <;> simp, ?_,by simp [Compatible]⟩
  have zero : D.atPrice t = 0 := sum_eq_zero fun j hj =>
    ite_eq_right fun u => active ⟨j,hj,u⟩
  simp [zero,prefixRent]

theorem window_price (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (h : Regional D) : D.earned + Grid.floorPrice L hc ≤ priceSlack W := by
  refine simultaneous W hc hT (window_cover D hc h) D.layerSet (D.layer_nonneg hc) ?_
  intro S w sub hs
  unfold WindowFamily.atPrice WindowFamily.earned
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  exact windowRent_eq (D.points_subset.trans sub) hs hc j (D.widths j hj)
    (sub (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_image_of_mem d.s hj))))))
    (sub (mem_union.mpr (.inr (mem_image_of_mem (fun j => ceiling d j (D.h j)) hj)))) _ _
    (D.valid_top j hj).inside

end Persistence
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Persistence.window_price

