import Reservations.SpokeAdvanceFloor

/-! The sampled reached-piece integral excludes the grid’s unchanged
components at each price. Refine both sets of integration points once. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 2000000
set_option maxRecDepth 9200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
namespace Thresholds
open Persistence
variable (P : Spokes.Partition (events L J)) (D : ℤ → Cell → ℝ)

def RegionalCover (T : Labels n) : Prop := ∀ j ∈ J, ∀ a ∈ P.cells, ∃ K O,
  L.PrefixPieces T (ceiling d j (cutoff a)) K O ∧
    D j a / 2 ≤ prefixRent c x (ceiling d j (cutoff a)) K O ∧
    ∀ V ∈ K, Located L j (ceiling d j (cutoff a)) V

theorem bands (ha : a ∈ P.cells) (p : within d j a t) :
    Band d j t ∧ Band d j (ceiling d j (cutoff a)) := by
  have lo := (Windows.floor_ge d j).trans (floor_ceiling d j
    ((by norm_num : (0:ℝ) ≤ 0.046).trans (P.bounds _ ha).1))
  have hi : ceiling d j a.2 < d.s (j+1) := Windows.inside_band d j (P.bounds _ ha).2.2
  have f : StrictMono (ceiling d j) :=
    fun _ _ h => mul_lt_mul_of_pos_left (add_lt_add_right h _) (Windows.floor_pos d j)
  have cut := P.inside (by norm_num) ha
  exact ⟨⟨lo.trans_lt p.1,p.2.trans hi.le⟩,⟨lo.trans_lt (f cut.1),(f cut.2).le.trans hi.le⟩⟩

theorem covered_both (hc : IsMetric c) (h : RegionalCover P D T) : Covers L T hc (credit P D) := by
  intro t _
  by_cases hit : ∃ z ∈ J ×ˢ P.cells, within d z.1 z.2 t
  · obtain ⟨⟨j,a⟩,mem,p⟩ := hit
    obtain ⟨hj,ha⟩ := mem_product.mp mem
    obtain ⟨K,O,H,paid,loc⟩ := h j hj a ha
    obtain ⟨w,eq⟩ := transfer P hj ha p H
    refine ⟨K,O,w,?_,?_⟩
    · rw [credit,eq,sum_eq_single_of_mem (j,a) mem,ite_eq_left p]
      · exact paid
      rintro ⟨k,b⟩ hne ne
      exact ite_eq_right fun q => ne (Prod.ext (disjoint P (mem_product.mp hne).2 ha q p).1
        (disjoint P (mem_product.mp hne).2 ha q p).2)
    obtain ⟨u,v⟩ := bands P ha p
    exact fun _ hu _ hV => separated u v hu (loc _ hV)
  refine ⟨∅,fun _ => ∅,by constructor <;> simp,?_,by simp [Compatible]⟩
  have zero : credit P D t = 0 := sum_eq_zero fun z hz =>
    ite_eq_right fun q => hit ⟨z,hz,q⟩
  simp [zero,prefixRent]

theorem integrated_both (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (h : RegionalCover P D T) : worth P D ≤ priceSlack W - Grid.floorPrice L hc :=
  le_sub_iff_add_le.mpr (simultaneous W hc hT (covered_both P D hc h)
    (grid P) (grid_nn P hc) (fun sub hs => layer_total P D sub hs))

end Thresholds
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Thresholds.integrated_both
