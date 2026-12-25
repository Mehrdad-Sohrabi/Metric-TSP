import Reservations.SpokeReached
import Reservations.SpokeCost
import Reservations.SpokeLocalTree

/-!
# Changing the tree of a reached piece in actual costs

The contact is a whole cell A. Its lower-level tree stays intact. The
remaining part of K obtains a tree Z containing every old edge below
the band in that part. We prove the cost change against the very credit
retained by the original price comparison, including the unit saving.
-/

noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Spokes.Windows
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {A J K : Piece n} {j : ℤ} {h : ℝ} {O Z M T : Labels n}

theorem child_cost (hc : IsMetric c) (hM : ∀ e ∈ M, c e < d.s j) :
    (∑ e ∈ M, clipped d e) + (∑ e ∈ M, rebate d j e) = M.card * floorPrice d j := by
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have hs : d.adjusted (d.s j) = floorPrice d j := by
    rw [d.adjusted_eq,d.base_at]
    exact max_eq_right (floor_ge d j)
  have hl : clipped d e ≤ floorPrice d j :=
    (d.adjusted_mono (hc.nonneg _) (hM e he).le).trans_eq hs
  rw [rebate,max_eq_right (sub_nonneg.mpr hl)]
  ring

/-- Local tree change with explicit lower-level edges on both sides. -/
theorem replacement_cost (P : Schedules d hx) (hc : IsMetric c)
    (hh : h ∈ Set.Ioc 0 0.07204) (sub : J ⊆ K) (inside : Z ⊆ insideLow c (ceiling d j h) J)
    (span : ∀ t, d.s j ≤ t → t ≤ ceiling d j h →
      (∑ e ∈ insideLow c t J, x e) ≤ ((Z.filter (fun e => c e < t)).card : ℝ))
    (lowM : ∀ e ∈ M, c e < d.s j)
    (kept : ∀ e ∈ O, c e < d.s j → e ∈ M ∪ Z)
    (old : O.card + 1 = K.card) (rest : Z.card + 1 = J.card)
    (child : M.card + 1 + J.card = K.card) :
    (∑ e ∈ M, clipped d e) + (∑ e ∈ Z, clipped d e) ≤
      (∑ e ∈ O, clipped d e) +
      ((∑ e ∈ O, widthLeft d j h e) - ∑ e ∈ insideEdges K, widthLeft d j h e * x e) +
      floorPrice d j * (h/2 * (cutSum x J - cutSum x K) - 1) := by
  have hi := integrated_lower P hc hh sub (inside.trans (filter_subset _ _)) span
  have ha := old_width d j h O
  have hb := new_width d j hh hc Z (fun e he => (mem_filter.mp (inside he)).2.le)
  have hm := child_cost hc lowM
  have hk := rebates_kept kept
  have old' : (O.card : ℝ) + 1 = K.card := by exact_mod_cast old
  have rest' : (Z.card : ℝ) + 1 = J.card := by exact_mod_cast rest
  have child' : (M.card : ℝ) + 1 + J.card = K.card := by exact_mod_cast child
  rw [show (O.card : ℝ) = K.card - (1:ℝ) by linarith only [old'],ceiling] at ha
  rw [show (Z.card : ℝ) = J.card - (1:ℝ) by linarith only [rest'],ceiling] at hb
  rw [show (M.card : ℝ) = K.card - J.card - (1:ℝ) by linarith only [child']] at hm
  linarith only [hi,ha,hb,hm,hk]

theorem below_cell (cell : d.Cell j A) {e : Label n} (ht : e ∈ T)
    (hin : e ∈ insideEdges K) (low : c e < d.s j) :
    e ∈ d.cellTree T j A ∨ e ∈ insideEdges (K \ A) := by
  induction e using Sym2.ind with
  | h u v =>
    obtain ⟨hne,hh⟩ := mem_insideEdges.mp hin
    have miss := cell.no_cut (d.band_lt.mpr low)
    by_cases hu : u ∈ A
    · have hv : v ∈ A := by
        by_contra h
        exact miss (mem_cutEdges_pair.mpr (.inl ⟨hu,h⟩))
      left
      refine mem_inter.mpr ⟨mem_inter.mpr ⟨ht,mem_filter.mpr ⟨?_,low⟩⟩,
        mem_insideEdges.mpr ⟨hne,fun z hz => ?_⟩⟩
      · exact insideEdges_subset K (mem_insideEdges.mpr ⟨hne,hh⟩)
      · rcases Sym2.mem_iff.mp hz with rfl|rfl
        · exact hu
        · exact hv
    · have hv : v ∉ A := fun h => miss (mem_cutEdges_pair.mpr (.inr ⟨h,hu⟩))
      right
      refine mem_insideEdges.mpr ⟨hne,fun z hz => mem_sdiff.mpr ⟨hh z hz,?_⟩⟩
      rcases Sym2.mem_iff.mp hz with rfl|rfl
      · exact hu
      · exact hv

/-- Produce the actual replacement Z for a good contact. The joinedness
premise is precisely the low-link clause of goodness, here on original
vertices after lifting the child links. -/
theorem replace_reached (hT : Greedy P.priorityKey T)
    (hc : IsMetric c) (hh : h ∈ Set.Ioc 0 0.07204) (contacts : Piece n)
    (hK : K ∈ P.reached T (ceiling d j h) contacts)
    (cell : d.Cell j A) (sub : A ⊆ K) (hne : (K \ A).Nonempty)
    (join : ∀ a ∈ K \ A, ∀ b ∈ K \ A, (edgeGraph (insideLow c (ceiling d j h) (K \ A))).Reachable a b) :
    let O := P.reachedTree T (ceiling d j h) K
    let M := d.cellTree T j A
    ∃ Z : Labels n, Z ⊆ insideLow c (ceiling d j h) (K \ A) ∧ (edgeGraph Z).IsAcyclic ∧
      (∀ a ∈ K \ A, ∀ b ∈ K \ A, (edgeGraph Z).Reachable a b) ∧
      (∀ e ∈ O, c e < d.s j → e ∈ M ∪ Z) ∧
      (∑ e ∈ M, clipped d e) + (∑ e ∈ Z, clipped d e) ≤
        (∑ e ∈ O, clipped d e) +
        ((∑ e ∈ O, widthLeft d j h e) - ∑ e ∈ insideEdges K, widthLeft d j h e * x e) +
        floorPrice d j * (h/2 * (cutSum x (K \ A) - cutSum x K) - 1) := by
  intro O M
  let B := O ∩ insideLow c (d.s j) (K \ A)
  have proper : K \ A ≠ univ := by
    obtain ⟨a,ha⟩ := cell.nonempty
    intro he
    have hm : a ∈ K \ A := by rw [he]; exact mem_univ _
    exact (mem_sdiff.mp hm).2 ha
  have bot := (floor_ge d j).trans (floor_ceiling d j hh.1.le)
  have subO : O ⊆ T := inter_subset_left.trans inter_subset_left
  have ac := isAcyclic_of_subset (show B ⊆ T from inter_subset_left.trans subO)
    (isAcyclic_edgeGraph_of_isSpanningTree hT.tree)
  obtain ⟨Z,hBZ,hZ,hac,hj,hcard,span⟩ := extend_window hx hne proper bot inter_subset_right ac join
  have kept : ∀ e ∈ O, c e < d.s j → e ∈ M ∪ Z := by
    intro e he hl
    exact mem_union.mpr ((below_cell cell (subO he) (mem_inter.mp he).2 hl).imp_right
      (fun hi => hBZ (mem_inter.mpr ⟨he,mem_filter.mpr ⟨hi,hl⟩⟩)))
  refine ⟨Z,hZ,hac,hj,kept,replacement_cost P hc hh sdiff_subset hZ span
    (cellTree_low T j A) kept (reached_card hT hK) hcard ?_⟩
  have hm : M.card + 1 = A.card := P.cellTree_card hT cell
  have hsub := card_sdiff_add_card_eq_card sub
  omega

end Reservations.Bands.Schedules
