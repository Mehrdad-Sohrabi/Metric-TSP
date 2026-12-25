import Reservations.SpokeAdvanceEarlyCluster

/-! Finite integration on the half-open window (.025,.046]. This
window is disjoint from all intervals in the spoke partition. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Early
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 1700000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i r : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
  {U V K : Piece n} {S : Finset (Fin L.m)}

def live (L : d.Schedules hx) (t : ℝ) (i : Fin L.m) :=
  during d (L.site i).level t ∧ Together L i

def charge (L : d.Schedules hx) (t : ℝ) :=
  (∑ i ∈ univ.filter (live L t), gap L i) / 2

def funds (L : d.Schedules hx) (i : Fin L.m) :=
  if Together L i then Windows.floorPrice d (L.site i).level * 0.0105 * gap L i else 0

def credit (L : d.Schedules hx) := ∑ i, funds L i

theorem funds_nn (L : d.Schedules hx) (i : Fin L.m) : 0 ≤ funds L i :=
  ite_nonneg (mul_nonneg (mul_nonneg (Windows.floor_pos _ _).le (by norm_num))
    (le_max_left ..)) le_rfl

theorem credit_nn (L : d.Schedules hx) : 0 ≤ credit L :=
  sum_nonneg fun _ _ => funds_nn L _

def grid (L : d.Schedules hx) : Finset ℝ :=
  univ.image (base L) ∪ univ.image (fun i => ceiling d (L.site i).level 0.046)

theorem grid_nn (L : d.Schedules hx) : ∀ t ∈ grid L, 0 ≤ t := by
  intro t ht
  rcases mem_union.mp ht with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact (Windows.floor_pos d _).le.trans (floor_ceiling d _ (by norm_num : (0:ℝ) ≤ 0.025))
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact (Windows.floor_pos d _).le.trans (floor_ceiling d _ (by norm_num : (0:ℝ) ≤ 0.046))

theorem width_eq (d : Bands c x) (j : ℤ) :
    d.compress (ceiling d j 0.046) - d.compress (ceiling d j 0.025) =
      Windows.floorPrice d j * 0.021 := by
  rw [Thresholds.compressed (by norm_num) (by norm_num),
    Thresholds.compressed (by norm_num) (by norm_num),sub_sub_sub_cancel_right,
    ceiling,ceiling]
  ring

theorem total {S : Finset ℝ} {w : ℝ → ℝ} (sub : grid L ⊆ S)
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s) :
    (∑ t ∈ S, w t * charge L t) = credit L := by
  simp only [charge,credit,sum_filter,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : Together L i
  · have hl : ceiling d (L.site i).level 0.025 ∈ grid L :=
      mem_union_left _ (mem_image_of_mem (base L) (mem_univ i))
    have hr : ceiling d (L.site i).level 0.046 ∈ grid L :=
      mem_union_right _ (mem_image_of_mem (fun i => ceiling d (L.site i).level 0.046) (mem_univ i))
    have le : ceiling d (L.site i).level 0.025 ≤ ceiling d (L.site i).level 0.046 :=
      mul_le_mul_of_nonneg_left (by norm_num) (Windows.floor_pos _ _).le
    have eq := (d.layer_interval hs (sub hl) (sub hr) le).trans (width_eq _ _)
    rw [funds,ite_eq_left h]
    have E : (∑ t ∈ S, w t * (if live L t i then gap L i else 0)) =
        Windows.floorPrice d (L.site i).level * 0.021 * gap L i := by
      rw [← eq,sum_mul]
      refine sum_congr rfl fun t _ => ?_
      simp only [live,h,and_true,during]
      split <;> simp
    rw [E]
    ring
  simp [live,funds,h]

theorem disjoint {E : Finset ℝ} (P : Spokes.Partition E)
    (ha : a ∈ P.cells) (p : Thresholds.within d j a t) (q : during d k t) : False := by
  have bounds := P.bounds _ ha
  have b : Band d j t :=
    ⟨((Windows.floor_ge d j).trans (floor_ceiling d j
      ((by norm_num : (0:ℝ) ≤ 0.046).trans bounds.1))).trans_lt p.1,
      p.2.trans (Windows.inside_band d j bounds.2.2).le⟩
  obtain rfl := one_level b q.band
  exact p.1.not_ge (q.2.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl bounds.1)
    (Windows.floor_pos _ _).le))

end Reservations.Assembly.Discount.Cutoff.Early
#print axioms Reservations.Assembly.Discount.Cutoff.Early.total
