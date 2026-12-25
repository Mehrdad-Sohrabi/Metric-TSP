import Reservations.HeadExterior
import Reservations.ChildPathLedger

/-!
# The child tolls of the nonmixed regional bill

The draft's nonmixed regional bill `paperBill R = Φ(e_R) + childToll false R` charges, at each
candidate child `U` of the region, the fee `toll·(e_U − e_*)₊ + d⁺_U` with
`d⁺_U = ½ min(s₀, 2.5(1 − b_U)) min(e_U, e_*)`. Candidates have excess at most `y`, and children
arrive at the price of their region (`Grid.child_info`). The toll part is therefore paid, child by
child, by the toll term `c_* toll (e − e_*)₊ 1{e ≤ y}` of the head allowance
(`toll_fits`, `tolls_fit`). The deduction `d⁺` is paid in the draft by the unused continuation
inside Lemma `head:joint`; it is at most `s₀ e_*/2` per candidate (`small_part_le`).

The regional part `Φ(e_R)` is paid at the region's own set, as a remaining child of its parent,
by the exterior term (`region_exterior_le`). `paper_fits` assembles both: the draft's nonmixed
bill is at most the exterior and toll terms of the head allowance at remaining children, plus two
explicit residuals: the regional prices of regions whose own set is removed (paid in the draft by
the sites' terms `V_i^h`), and the small deductions `d⁺` (paid by the unused continuation of
`head:joint`).
-/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Controls.Region
open scoped Classical
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- The nonmixed child fee: the toll above `e_*` plus the small deduction. -/
theorem fee_false (z u : ℝ) : fee false z u =
    (Column.toll:ℝ)*max 0 (u-Column.fixed) + min s0 (2.5*(1-z))*min u (Column.fixed:ℝ)/2 := by
  unfold fee charge
  simp

theorem candidate_child (R : Region d) {U : Piece (n+1)} (hU : U ∈ (H.localPlan R).candidates) :
    U ∈ R.children :=
  (H.localPlan R).final_sub (mem_filter.mp hU).1

theorem candidate_small (R : Region d) {U : Piece (n+1)} (hU : U ∈ (H.localPlan R).candidates) :
    Grid.excess x U ≤ (Column.y:ℝ) := by
  have h := (mem_filter.mp hU).2.2.1
  unfold Grid.excess
  split
  · norm_num [Column.y]
  · simpa [Incidence.paperPolicy] using h

/-- **The toll at one candidate fits the head allowance's toll term at that child.** -/
theorem toll_fits (hc : IsMetric c) (R : Region d) {U : Piece (n+1)}
    (hU : U ∈ (H.localPlan R).candidates) :
    R.price*((Column.cQ:ℝ)*((Column.toll:ℝ)*max 0 (Grid.excess x U - Column.fixed))) ≤
      Grid.arrival hc d.u U * Child.tollTerm (Grid.excess x U) := by
  obtain ⟨_,harr⟩ := Grid.child_info hc R (H.candidate_child R hU)
  rw [harr]
  unfold Child.tollTerm
  rw [ite_eq_left (H.candidate_small R hU)]
  have hp : 0 < R.price := d.positive _
  have hcq : (Column.cQ:ℝ) ≤ (Column.cStar:ℝ) := by
    norm_num [Column.cStar,Column.cQ,Column.mu,Column.rho,Column.gamma,Column.J,Column.t,
      Column.p]
  have ht : 0 ≤ (Column.toll:ℝ)*max 0 (Grid.excess x U - Column.fixed) :=
    mul_nonneg (by norm_num [Column.toll]) (le_max_left _ _)
  have h1 := mul_le_mul_of_nonneg_right hcq ht
  have h2 := mul_le_mul_of_nonneg_left h1 hp.le
  calc R.price*((Column.cQ:ℝ)*((Column.toll:ℝ)*max 0 (Grid.excess x U - Column.fixed)))
      ≤ R.price*((Column.cStar:ℝ)*((Column.toll:ℝ)*max 0 (Grid.excess x U - Column.fixed))) := h2
    _ = R.price*((Column.cStar:ℝ)*(Column.toll:ℝ)*max 0 (Grid.excess x U - Column.fixed)) := by
        ring

/-- **The tolls of a region** fit the toll terms of its candidate children. -/
theorem tolls_fit (hc : IsMetric c) (R : Region d) :
    R.price*((Column.cQ:ℝ)*∑ U ∈ (H.localPlan R).candidates,
      (Column.toll:ℝ)*max 0 (Grid.excess x U - Column.fixed)) ≤
      ∑ U ∈ (H.localPlan R).candidates, Grid.arrival hc d.u U * Child.tollTerm (Grid.excess x U) := by
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun U hU => H.toll_fits hc R hU

/-- The small deduction is at most `s₀ e_*/2` per candidate. -/
theorem small_part_le {z u : ℝ} (hz : z ≤ 1) (hu : 0 ≤ u) :
    min s0 (2.5*(1-z))*min u (Column.fixed:ℝ)/2 ≤ s0*(Column.fixed:ℝ)/2 := by
  have hs : 0 ≤ s0 := by norm_num [s0,φ]
  have hf : (0:ℝ) ≤ (Column.fixed:ℝ) := by norm_num [Column.fixed]
  have h1 : min s0 (2.5*(1-z)) ≤ s0 := min_le_left _ _
  have h2 : min u (Column.fixed:ℝ) ≤ (Column.fixed:ℝ) := min_le_right _ _
  have h3 : 0 ≤ min s0 (2.5*(1-z)) := le_min hs (by linarith)
  have h4 : 0 ≤ min u (Column.fixed:ℝ) := le_min hu hf
  nlinarith [mul_le_mul h1 h2 h4 hs]

/-- The toll part of the nonmixed child fees of a region. -/
def tollPart (R : Region d) : ℝ :=
  if eligibleRegion R then
    ∑ U ∈ (H.localPlan R).candidates, (Column.toll:ℝ)*max 0 (Grid.excess x U - Column.fixed)
  else 0

/-- The small deductions `d⁺` of the nonmixed child fees of a region. -/
def smallPart (R : Region d) : ℝ :=
  if eligibleRegion R then
    ∑ U ∈ (H.localPlan R).candidates,
      min s0 (2.5*(1-R.outer U))*min (Grid.excess x U) (Column.fixed:ℝ)/2
  else 0

theorem childToll_split (R : Region d) :
    H.childToll false R = H.tollPart R + H.smallPart R := by
  unfold childToll tollPart smallPart
  split_ifs
  · rw [← sum_add_distrib]
    exact sum_congr rfl fun U _ => fee_false _ _
  · simp

/-- The regional price of a region whose own set is removed, or is all cities. -/
def removedPhi (R : Region d) : ℝ :=
  if R.P ∈ H.removals ∨ R.P = univ then R.price*phiBill (Grid.excess x R.P) else 0

/-- On members that are not removed, the active sum is the sum over all of them. -/
theorem active_eq (hc : IsMetric c) (f : Finset (Fin (n+1)) → ℝ) :
    Grid.bill hc d.u H.removals f =
      ∑ U ∈ (Grid.members c).filter (fun U => U ∉ H.removals), Grid.arrival hc d.u U * f U := by
  have h := Grid.active_sum hc (Grid.shift_ok d) H.removals f
  have h2 := sum_filter_add_sum_filter_not (Grid.members c) (fun U => U ∉ H.removals)
    (fun U => Grid.arrival hc d.u U * f U)
  have h3 : (Grid.members c).filter (fun U => ¬ U ∉ H.removals) = Grid.members c ∩ H.removals := by
    ext U
    simp [mem_inter]
  rw [h3] at h2
  unfold Grid.bill
  linarith only [h,h2]

theorem exterior_nn {e : ℝ} (he : 0 ≤ e) : 0 ≤ Child.exterior e := by
  have h := exterior_ge_bill he
  have hb := bill_nn he
  have hk : (0:ℝ) ≤ (Column.chi:ℝ)*(Column.cQ:ℝ) := by
    norm_num [Column.chi,Column.mu,Column.rho,Column.cQ]
  nlinarith [mul_nonneg hk hb]

theorem tollTerm_nn (e : ℝ) : 0 ≤ Child.tollTerm e := by
  unfold Child.tollTerm
  split
  · have h1 : (0:ℝ) ≤ (Column.cStar:ℝ)*(Column.toll:ℝ) := by
      norm_num [Column.cStar,Column.toll,Column.cQ,Column.mu,Column.rho,Column.gamma,Column.J,
        Column.t,Column.p]
    exact mul_nonneg h1 (le_max_left _ _)
  · exact le_rfl

/-- **Regional prices at remaining region sets.** -/
theorem phi_fits (hc : IsMetric c) :
    (Column.cQ:ℝ)*∑ R : Region d, R.price*phiBill (Grid.excess x R.P) ≤
      Grid.bill hc d.u H.removals (fun U => Child.exterior (Grid.excess x U)) +
      (Column.cQ:ℝ)*∑ R : Region d, H.removedPhi R := by
  classical
  set A := (univ : Finset (Region d)).filter fun R => ¬ (R.P ∈ H.removals ∨ R.P = univ)
  have hsplit : (Column.cQ:ℝ)*∑ R : Region d, R.price*phiBill (Grid.excess x R.P) =
      ∑ R ∈ A, R.price*((Column.cQ:ℝ)*phiBill (Grid.excess x R.P)) +
      (Column.cQ:ℝ)*∑ R : Region d, H.removedPhi R := by
    rw [mul_sum,mul_sum]
    unfold removedPhi
    have := sum_filter_add_sum_filter_not (univ : Finset (Region d))
      (fun R => ¬ (R.P ∈ H.removals ∨ R.P = univ))
      (fun R => (Column.cQ:ℝ)*(R.price*phiBill (Grid.excess x R.P)))
    rw [← this]
    congr 1
    · exact sum_congr rfl fun R _ => by ring
    · rw [sum_filter]
      refine sum_congr rfl fun R _ => ?_
      split_ifs with h1 h2 <;> simp_all
  rw [hsplit]
  refine add_le_add ?_ le_rfl
  have hA : ∀ R ∈ A, R.price*((Column.cQ:ℝ)*phiBill (Grid.excess x R.P)) ≤
      Grid.arrival hc d.u R.P * Child.exterior (Grid.excess x R.P) := fun R hR =>
    region_exterior_le (hx := hx) hc R (fun h => (mem_filter.mp hR).2 (.inr h))
  refine (sum_le_sum hA).trans ?_
  rw [← sum_image (f := fun U => Grid.arrival hc d.u U * Child.exterior (Grid.excess x U))
    (fun R _ R' _ h => Region.P_injective h)]
  rw [active_eq H hc]
  apply sum_le_sum_of_subset_of_nonneg
  · intro U hU
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hU
    have hn := (mem_filter.mp hR).2
    push Not at hn
    exact mem_filter.mpr ⟨(Grid.region_birth hc R hn.2).1,hn.1⟩
  · intro U hU _
    have hm := (mem_filter.mp hU).1
    exact mul_nonneg (Grid.prices_nn hc (Grid.shift_ok d) hm).1
      (exterior_nn (Grid.excess_nn hx hm))

/-- **Tolls at candidate children.** -/
theorem tolls_fit_all (hc : IsMetric c) :
    (Column.cQ:ℝ)*∑ R : Region d, R.price*H.tollPart R ≤
      Grid.bill hc d.u H.removals (fun U => Child.tollTerm (Grid.excess x U)) := by
  classical
  set E := (univ : Finset (Region d)).filter fun R => eligibleRegion R
  have h1 : (Column.cQ:ℝ)*∑ R : Region d, R.price*H.tollPart R =
      ∑ R ∈ E, R.price*((Column.cQ:ℝ)*∑ U ∈ (H.localPlan R).candidates,
        (Column.toll:ℝ)*max 0 (Grid.excess x U - Column.fixed)) := by
    rw [mul_sum,sum_filter]
    refine sum_congr rfl fun R _ => ?_
    unfold tollPart
    split_ifs <;> ring
  rw [h1]
  refine (sum_le_sum fun R _ => H.tolls_fit hc R).trans ?_
  have hdisj : (E : Set (Region d)).PairwiseDisjoint fun R => (H.localPlan R).candidates := by
    intro R _ R' _ hne
    refine disjoint_left.mpr fun U h h' => hne ?_
    exact Grid.child_unique (H.candidate_child R h) (H.candidate_child R' h')
  rw [← sum_biUnion hdisj, active_eq H hc]
  apply sum_le_sum_of_subset_of_nonneg
  · intro U hU
    obtain ⟨R,-,hR⟩ := mem_biUnion.mp hU
    refine mem_filter.mpr ⟨(Grid.child_info hc R (H.candidate_child R hR)).1,?_⟩
    exact H.final_not_removed (mem_filter.mp hR).1
  · intro U hU _
    exact mul_nonneg (Grid.prices_nn hc (Grid.shift_ok d) (mem_filter.mp hU).1).1 (tollTerm_nn _)

/-- **The nonmixed regional bill against the head allowance.** The draft's nonmixed bill is at
most the exterior and toll terms of the head allowance at remaining children, plus the regional
prices of regions whose own set is removed (or is all cities) and the small deductions `d⁺`. -/
theorem paper_fits (hc : IsMetric c) :
    (Column.cQ:ℝ)*H.paperTotal ≤
      Grid.bill hc d.u H.removals (fun U => Child.exterior (Grid.excess x U) +
        Child.tollTerm (Grid.excess x U)) +
      (Column.cQ:ℝ)*∑ R : Region d, H.removedPhi R +
      (Column.cQ:ℝ)*∑ R : Region d, R.price*H.smallPart R := by
  have hp := H.phi_fits hc
  have ht := H.tolls_fit_all hc
  have hb : Grid.bill hc d.u H.removals (fun U => Child.exterior (Grid.excess x U) +
      Child.tollTerm (Grid.excess x U)) =
      Grid.bill hc d.u H.removals (fun U => Child.exterior (Grid.excess x U)) +
      Grid.bill hc d.u H.removals (fun U => Child.tollTerm (Grid.excess x U)) := by
    unfold Grid.bill
    rw [← sum_add_distrib]
    exact sum_congr rfl fun U _ => by ring
  have hsum : (Column.cQ:ℝ)*H.paperTotal =
      (Column.cQ:ℝ)*∑ R : Region d, R.price*phiBill (Grid.excess x R.P) +
      (Column.cQ:ℝ)*∑ R : Region d, R.price*H.tollPart R +
      (Column.cQ:ℝ)*∑ R : Region d, R.price*H.smallPart R := by
    unfold paperTotal paperBill
    simp only [childToll_split]
    rw [← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun R _ => by ring
  rw [hsum,hb]
  linarith only [hp,ht]

/-- The small deductions are at most `s₀ e_*/2` per candidate. -/
theorem smallPart_le (R : Region d) :
    H.smallPart R ≤ s0*(Column.fixed:ℝ)/2*(H.localPlan R).candidates.card := by
  unfold smallPart
  split
  · rw [mul_comm,← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun U hU => ?_
    have hz : R.outer U ≤ 1 := ((mem_filter.mp hU).2.2.2).le
    by_cases he : 0 ≤ Grid.excess x U
    · exact small_part_le hz he
    · have hs : 0 ≤ min s0 (2.5*(1-R.outer U)) := le_min (by norm_num [s0,φ]) (by linarith)
      have hm : min (Grid.excess x U) (Column.fixed:ℝ) ≤ 0 :=
        (min_le_left _ _).trans (le_of_not_ge he)
      have h0 : 0 ≤ s0*(Column.fixed:ℝ)/2 := by norm_num [s0,φ,Column.fixed]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hs hm]
  · have : (0:ℝ) ≤ s0*(Column.fixed:ℝ)/2*(H.localPlan R).candidates.card :=
      mul_nonneg (by norm_num [s0,φ,Column.fixed]) (Nat.cast_nonneg _)
    simpa using this

end Reservations.Bands.Schedules
