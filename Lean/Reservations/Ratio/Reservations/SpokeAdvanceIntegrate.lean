import Reservations.SpokeAdvanceCharges

/-! Integrate reached-piece losses on disjoint price windows at the
actual sampled thresholds. Every compressed layer contributes to at
most one window, with endpoint ties assigned to its upper layer. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 380000
set_option maxRecDepth 9200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
namespace Thresholds
variable (P : Spokes.Partition (events L J)) (D : ℤ → Cell → ℝ)

def grid :=
  L.points ∪ ((J ×ˢ P.cells).image fun z => ceiling d z.1 z.2.1) ∪
    ((J ×ˢ P.cells).image fun z => ceiling d z.1 z.2.2)

def credit (t : ℝ) :=
  ∑ z ∈ J ×ˢ P.cells, if within d z.1 z.2 t then D z.1 z.2 / 2 else 0

def worth := ∑ j ∈ J, Windows.floorPrice d j * ((∑ a ∈ P.cells, width a * D j a)/2)

theorem points : L.points ⊆ grid P := subset_union_left.trans subset_union_left

theorem grid_nn (hc : IsMetric c) : ∀ t ∈ grid P, 0 ≤ t := by
  intro t ht
  rcases mem_union.mp ht with g|g
  · rcases mem_union.mp g with g|g
    · exact L.nonneg_points hc t g
    obtain ⟨⟨j,a⟩,mem,rfl⟩ := mem_image.mp g
    have h := P.bounds a (mem_product.mp mem).2
    exact (Windows.floor_pos d j).le.trans (floor_ceiling d j ((by norm_num : (0:ℝ) ≤ 0.046).trans h.1))
  obtain ⟨⟨j,a⟩,mem,rfl⟩ := mem_image.mp g
  have h := P.bounds a (mem_product.mp mem).2
  exact (Windows.floor_pos d j).le.trans (floor_ceiling d j
    (((by norm_num : (0:ℝ) ≤ 0.046).trans h.1).trans h.2.1.le))

theorem compressed {h : ℝ} (lo : 0 ≤ h) (hi : h ≤ 0.07204) :
    d.compress (ceiling d j h) =
      ceiling d j h - (Column.u:ℝ) * (d.s j / (1 - 1/(Column.mu:ℝ))) := by
  have lb := floor_ceiling d j lo
  have l := (Windows.floor_ge d j).trans lb
  have u : ceiling d j h < d.s (j+1) := Windows.inside_band d j hi
  unfold Windows.floorPrice at lb
  rw [d.compress_edge l u,d.adjusted_eq,d.base_eq l u,max_eq_left lb]

theorem grid_left (hj : j ∈ J) (ha : a ∈ P.cells) : ceiling d j a.1 ∈ grid P := by
  have pair : (j,a) ∈ J ×ˢ P.cells := mem_product.mpr ⟨hj,ha⟩
  exact mem_union_left _ (mem_union_right _ (mem_image_of_mem
    (fun z : ℤ × Cell => ceiling d z.1 z.2.1) pair))

theorem grid_right (hj : j ∈ J) (ha : a ∈ P.cells) : ceiling d j a.2 ∈ grid P := by
  have pair : (j,a) ∈ J ×ˢ P.cells := mem_product.mpr ⟨hj,ha⟩
  exact mem_union_right _ (mem_image_of_mem (fun z : ℤ × Cell => ceiling d z.1 z.2.2) pair)

theorem width_eq (ha : a ∈ P.cells) :
    d.compress (ceiling d j a.2) - d.compress (ceiling d j a.1) = Windows.floorPrice d j * width a := by
  obtain ⟨l,lt,u⟩ := P.bounds a ha
  have lo := (by norm_num : (0:ℝ) ≤ 0.046).trans l
  rw [compressed (lo.trans lt.le) u,compressed lo (lt.le.trans u),sub_sub_sub_cancel_right,
    ceiling,ceiling,←mul_sub,add_sub_add_left_eq_sub]
  rfl

theorem interval_width {S : Finset ℝ} {w : ℝ → ℝ} (sub : grid P ⊆ S)
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s)
    (hj : j ∈ J) (ha : a ∈ P.cells) :
    (∑ t ∈ S, if within d j a t then w t else 0) = Windows.floorPrice d j * width a := by
  have le : ceiling d j a.1 ≤ ceiling d j a.2 :=
    mul_le_mul_of_nonneg_left (add_le_add le_rfl (P.bounds a ha).2.1.le) (Windows.floor_pos d j).le
  refine Eq.trans ?_ ((d.layer_interval hs (sub (grid_left P hj ha)) (sub (grid_right P hj ha)) le).trans
    (width_eq P ha))
  refine sum_congr rfl fun t _ => ?_
  by_cases p : within d j a t
  · exact (ite_eq_left p).trans (ite_eq_left (show ceiling d j a.1 < t ∧ t ≤ ceiling d j a.2 from p)).symm
  exact (ite_eq_right p).trans (ite_eq_right (show ¬ (ceiling d j a.1 < t ∧ t ≤ ceiling d j a.2) from p)).symm

theorem layer_total {S : Finset ℝ} {w : ℝ → ℝ} (sub : grid P ⊆ S)
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s) :
    (∑ t ∈ S, w t * credit P D t) = worth P D := by
  unfold credit worth
  simp only [mul_sum]
  rw [sum_comm,sum_product]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_div,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  calc
    _ = (∑ t ∈ S, if within d j a t then w t else 0) * (D j a / 2) := by
      rw [sum_mul]
      refine sum_congr rfl fun t _ => ?_
      dsimp only
      split <;> simp
    _ = _ := by rw [interval_width P sub hs hj ha]; ring

def Covered (T : Labels n) : Prop := ∀ j ∈ J, ∀ a ∈ P.cells, ∃ K O,
  L.PrefixPieces T (ceiling d j (cutoff a)) K O ∧
    D j a / 2 ≤ prefixRent c x (ceiling d j (cutoff a)) K O

theorem fits (h : Covered P D T) (t : ℝ) :
    ∃ K O, L.PrefixPieces T t K O ∧ credit P D t ≤ prefixRent c x t K O := by
  by_cases hit : ∃ z ∈ J ×ˢ P.cells, within d z.1 z.2 t
  · obtain ⟨⟨j,a⟩,mem,p⟩ := hit
    obtain ⟨hj,ha⟩ := mem_product.mp mem
    obtain ⟨K,O,H,paid⟩ := h j hj a ha
    obtain ⟨w,eq⟩ := transfer P hj ha p H
    refine ⟨K,O,w,?_⟩
    rw [credit,eq,sum_eq_single_of_mem (j,a) mem,ite_eq_left p]
    · exact paid
    rintro ⟨k,b⟩ hne ne
    exact ite_eq_right fun q => ne (Prod.ext (disjoint P (mem_product.mp hne).2 ha q p).1
      (disjoint P (mem_product.mp hne).2 ha q p).2)
  refine ⟨∅,fun _ => ∅,by constructor <;> simp,?_⟩
  have zero : credit P D t = 0 := sum_eq_zero fun z hz =>
    ite_eq_right fun q => hit ⟨z,hz,q⟩
  simp [zero,prefixRent]

theorem integrated (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (h : Covered P D T) : worth P D ≤ priceSlack W := by
  obtain ⟨w,hw,h0,hs⟩ := d.weights _ (grid_nn P hc)
  have paid := W.integrated_pieces (points P) hw h0 hs (fun t _ _ => fits P D h t) hT
  rw [layer_total P D Subset.rfl hs] at paid
  unfold priceSlack
  linarith only [paid]

end Thresholds
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Thresholds.integrated
