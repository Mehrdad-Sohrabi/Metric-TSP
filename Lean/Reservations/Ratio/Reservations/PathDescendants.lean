import Reservations.PathPriceFamily

/-!
# Section 6.2, the descendant term of the label quotation

For a label merging at R, record the price of each lower region
having an ordinary child containing one of its ends. Such incidence
is exterior at that child. The comparison to Q_O uses all such
incidences, not just the one at the highest relevant level.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Region.Schedule Grid Paths.Global Paths.Search Route
set_option maxHeartbeats 2700000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (L : d.Schedules hx) {R S : d.Region} {W : Piece n} {e : Label n}

theorem quoted_B_nn : 0 ≤ (Column.B:ℝ) :=
  by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.B)

def descending (R : d.Region) (e : Label n) :=
  ∑ S : d.Region, ∑ W ∈ (L.localPlan S).ordinary,
    if S.level < R.level ∧ ∃ u ∈ e, u ∈ W then S.price else 0

def belowCharge (R : d.Region) (e : Label n) := L.descending R e / R.price

def incidenceFee (e : Label n) := (Column.B:ℝ)/toll * L.tax e

theorem below_nn (R : d.Region) (e : Label n) : 0 ≤ L.belowCharge R e :=
  div_nonneg (sum_nonneg fun S _ => sum_nonneg fun _ _ =>
    ite_nonneg (d.positive S.level).le le_rfl) (d.positive _).le

theorem incidenceFee_nn (e) : 0 ≤ L.incidenceFee e :=
  mul_nonneg (div_nonneg quoted_B_nn toll_pos.le) (L.tax_nn _)

theorem descending_missed (he : Internal R.children e) (hw : W ∈ (L.localPlan S).ordinary)
    (h : S.level < R.level ∧ ∃ u ∈ e, u ∈ W) : e ∈ L.missedSet S W := by
  have hc := (L.localPlan S).final_sub ((L.localPlan S).ordinary_final hw)
  induction e using Sym2.ind with
  | _ i j =>
    obtain ⟨hs,u,hu,hw⟩ := h
    rcases Sym2.mem_iff.mp hu with rfl|rfl
    · exact L.label_cross hs hc hw he
    rw [Sym2.eq_swap] at he ⊢
    exact L.label_cross hs hc hw he

theorem descendant_limit (he : Internal R.children e) :
    R.price*((Column.B:ℝ)*L.belowCharge R e) ≤ L.incidenceFee e := by
  have h : toll * L.descending R e ≤ L.tax e := by
    rw [L.tax_eq,descending,mul_sum]
    refine sum_le_sum fun S _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun W hw => ?_
    split
    next hs => rw [ite_eq_left (L.descending_missed he hw hs)]
    rw [mul_zero]
    exact ite_nonneg (mul_nonneg toll_pos.le (d.positive S.level).le) le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (div_nonneg quoted_B_nn toll_pos.le))
  have hp : 0 < R.price := d.positive _
  rw [belowCharge,mul_left_comm,mul_div_cancel₀ _ hp.ne',← mul_assoc,div_mul_cancel₀ _ toll_pos.ne']

theorem incidenceFee_total :
    (∑ e ∈ edgeFinset n, L.incidenceFee e * x e) = (Column.B:ℝ)*L.QO := by
  unfold incidenceFee
  simp only [mul_assoc,← mul_sum,L.tax_total]
  rw [← mul_assoc,div_mul_cancel₀ _ toll_pos.ne']

def quoted (chords : ∀ R, Labels (L.localPlan R).final.card) (R : d.Region) :
    (L.localPlan R).PriceSeed :=
  ⟨chords R,fun e => (Column.B:ℝ)*L.belowCharge R e,
    fun _ => mul_nonneg quoted_B_nn (L.below_nn _ _)⟩

end Reservations.Bands.Schedules
