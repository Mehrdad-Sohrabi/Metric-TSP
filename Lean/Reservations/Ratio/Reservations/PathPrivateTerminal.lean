import Reservations.PathWitnessPayment

/-!
# Lemma 6.2, private terminals and ordinary children

The child budget uses the exact allowances B_w, p_w, t_w. At an ordinary
child the entire t_w is set aside for edits. Private terminals are paid a
unit while keeping both reserves. No articulation or leaf estimate is
assumed in these payments.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V : Piece n} {J : Finset (Piece n)}

def editAllowance (U : Piece n) := if U ∈ q.ordinary then allowance R U else 0

def incidenceBase (U : Piece n) :=
  q.loss U - netArt R U - q.editAllowance U + q.otherFee U / oddsQ +
    q.markFee U + q.endpointFee U / (2*thresholdQ)

theorem allowance_nn (hx : x ∈ subtourLP n) (hu : U ∈ q.final) :
    0 ≤ allowance R U := by
  have e := R.child_excess hx (q.final_sub hu)
  have h : 0 ≤ 2*(Column.theta:ℝ) := theta_twice.le
  simp only [allowance]
  split_ifs
  · exact div_nonneg e h
  · exact div_nonneg e (by norm_num)
  · exact le_rfl
  · linarith only [min_le_left (1:ℝ) (R.outer U)]
  exact le_max_right _ _

theorem articulation_fee_le (R : Region d) (hx : x ∈ subtourLP n) (U : Piece n) :
    articulationFee R U ≤ min (1/4) (R.outer U/2) := by
  have h : (Column.mu:ℝ)*Column.gamma/Column.R ≤ 1/2 := by
    have hh := (Rat.cast_le (K := ℝ)).mpr (by decide +kernel : Column.mu*Column.gamma/Column.R ≤ 1/2)
    push_cast at hh
    exact hh
  have b := R.outer_nn hx U
  rw [articulationFee]
  split
  · have hm := mul_le_mul_of_nonneg_right h (le_min b (by norm_num : (0:ℝ) ≤ 1/2))
    exact le_min (by linarith only [hm,min_le_right (R.outer U) (1/2)])
      (by linarith only [hm,min_le_left (R.outer U) (1/2)])
  exact le_min (by norm_num) (div_nonneg b (by norm_num))

theorem reserve_free (hx : x ∈ subtourLP n) (hu : U ∈ q.final) (hb : R.outer U ≤ 1) :
    reserveFee R U = 0 := by
  rw [reserveFee]
  split
  · exact max_eq_right (by linarith only [hb,R.child_excess hx (q.final_sub hu)])
  rfl

theorem reserves_fit (hx : x ∈ subtourLP n) (hu : U ∈ q.final) :
    articulationFee R U + reserveFee R U ≤ R.outer U := by
  obtain ⟨hi,hb⟩ := le_min_iff.mp (articulation_fee_le R hx U)
  have b := R.outer_nn hx U
  rw [reserveFee]
  split
  · rw [add_max]
    exact max_le (by linarith only [hi,R.child_excess hx (q.final_sub hu)])
      (by linarith only [hb,b])
  linarith only [hb,b]

theorem available_base (hx : x ∈ subtourLP n) (U) :
    q.loss U - netArt R U - q.editAllowance U ≤ q.incidenceBase U := by
  rw [incidenceBase]
  exact ((le_add_of_nonneg_right (div_nonneg (q.otherFee_nn hx U) oddsQ_pos.le)).trans
    (le_add_of_nonneg_right (q.markFee_nn U))).trans
      (le_add_of_nonneg_right (div_nonneg (q.endpointFee_nn U) theta_twice.le))

theorem ordinary_paid (hx : x ∈ subtourLP n) (ho : U ∈ q.ordinary) :
    q.loss U ≤ q.incidenceBase U := by
  obtain ⟨hc,_⟩ := mem_filter.mp ho
  obtain ⟨hu,_,_,⟨A,ha⟩,_,hl⟩ := mem_filter.mp hc
  have hn : ¬ articulation R U := not_not.mpr ha.initial
  have hb := q.reserve_free hx hu ((q.exterior_le_loss hx hu).trans hl.le)
  have h := q.available_base hx U
  rw [netArt,articulationFee,ite_eq_right hn,hb,editAllowance,ite_eq_left ho] at h
  linarith only [h]

theorem exposed_paid (hx : x ∈ subtourLP n) (hu : U ∈ q.final)
    (hd : q.isolatedByRemoval U) (ho : U ∉ q.ordinary) :
    1 ≤ q.incidenceBase U + q.retainedSupplement U := by
  have h := q.available_base hx U
  rw [netArt,editAllowance,ite_eq_right ho] at h
  rw [retainedSupplement,ite_eq_left hd]
  linarith only [h,q.reserves_fit hx hu,q.allowance_nn hx hu,le_max_right 0 (1+R.outer U-q.loss U)]

theorem safe_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J \ q.joints) (ho : U ∉ q.ordinary) (ha : ∃ a, q.Safe U a) :
    1 ≤ q.incidenceBase U := by
  have hf := q.blocks.sub _ (mem_filter.mp hj).1 (mem_sdiff.mp hu).1
  have hn : ¬articulation R U := not_not.mpr ha.choose_spec.initial
  have hb := q.exterior_le_loss hx hf
  have h := q.available_base hx U
  rw [netArt,articulationFee,ite_eq_right hn,editAllowance,ite_eq_right ho] at h
  have ht := q.allowance_nn hx hf
  rcases le_or_gt 1 (q.loss U) with hl|hl
  · have hr : reserveFee R U ≤ q.loss U - 1 := by
      rw [reserveFee]
      split
      · exact max_le (by linarith only [hb,R.child_excess hx (q.final_sub hf)]) (sub_nonneg.mpr hl)
      exact sub_nonneg.mpr hl
    linarith only [h,ht,hr]
  have hr := q.reserve_free hx hf (hb.trans hl.le)
  by_cases he : cutSum x U-2 ≤ (Column.y:ℝ)
  · have hi : ¬q.isolatedByRemoval U := fun h => h.2 ha
    have hh := q.private_paid hx hq hj hu ho
    rw [rankBudget,exposedFee,ite_eq_right hi,rankExcess,ite_eq_right (mem_sdiff.mp hu).2,
      ite_eq_left (show cutSum x U-2 ≤ Incidence.paperPolicy.y from he)] at hh
    rw [incidenceBase,netArt,articulationFee,ite_eq_right hn,hr,editAllowance,ite_eq_right ho]
    split at hh
    next hp =>
      have ht' : allowance R U = (cutSum x U - 2) / (2*thresholdQ) := by
        simp only [allowance,ite_eq_left he,ite_eq_left (show R.outer U ≤ (Column.theta:ℝ)
          from hb.trans hp.2)]
        rfl
      rw [ht']
      linarith only [hh]
    linarith only [hh,ht]
  have ht' : allowance R U = max (1 - R.outer U) 0 := by
    simp only [allowance,ite_eq_right he,ite_eq_right hn]
  linarith only [h,ht',hr,hb,le_max_left (1-R.outer U) 0]

/-- Every terminal of a cyclic block that is not shared by two blocks
can pay its unit with the exact charges in Lemma 6.2. -/
theorem private_terminal_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J \ q.joints) (ho : U ∉ q.ordinary) :
    1 ≤ q.incidenceBase U + q.retainedSupplement U := by
  by_cases ha : ∃ a, q.Safe U a
  · exact (q.safe_paid hx hq hj hu ho ha).trans (le_add_of_nonneg_right
      ((q.exposedFee_nn U).trans (q.exposed_retained hx U)))
  exact q.exposed_paid hx (q.blocks.sub _ (mem_filter.mp hj).1 (mem_sdiff.mp hu).1)
    ⟨⟨J,hj,hu⟩,ha⟩ ho

end Reservations.Bands.Region.Schedule
