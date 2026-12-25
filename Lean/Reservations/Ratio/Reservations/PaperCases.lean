import Reservations.PaperHomSharp

/-!
# Cases of the single-representation comparison in §13

The low witness cases include the count 112 in the loss and gains
of 75/512, 87/512 and 39/256. The high witness cases use the charged
comparison for both designations. We retain any residual gain or loss
as an explicit hypothesis.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1750000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

def LowGain {j : J} (q : D.SinglePair j) (e : ℝ) : Prop :=
  e ≤ 158 ∨ (¬D.Represented (D.mark q.k) ∧ e ≤ 369) ∨
    (¬D.Represented (D.mark q.i) ∧ e ≤ 211)

theorem low_gain (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.ht q.i ≤ D.height (D.mark q.k)) {e : ℝ}
    (he : LowGain q e) (b : Bool) :
    33/256 + e/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b := by
  have h₁ := M.witness_gain hh g S q b
  have h₂ := M.low_loss hh g q hl
  have ht : 15/128 ≤ M.picked q.k q.c := M.accepted hh g S q.k q.c
  have hb : 15/128 ≤ M.picked q.i q.b := M.accepted hh g S q.i q.b
  rcases he with he|⟨hu,he⟩|⟨hu,he⟩
  · apply count_shiftP (g₀ := 75/512) he (by norm_num [Signed.T])
    linarith only [h₁,h₂,ht,hb]
  · have hr : 9/64 ≤ M.picked q.k q.c := M.accepted_unrep hh g S q.k q.c hu
    apply count_shiftP (g₀ := 87/512) he (by norm_num [Signed.T])
    linarith only [h₁,h₂,hr,hb]
  · have hr : 9/64 ≤ M.picked q.i q.b := M.accepted_unrep hh g S q.i q.b hu
    apply count_shiftP (g₀ := 39/256) he (by norm_num [Signed.T])
    linarith only [h₁,h₂,ht,hr]

structure EarlyTests {j : J} (q : D.SinglePair j) : Prop where
  excl : ∀ ω, ∀ S ∈ (M.tests ω).excl q.k, ∀ v ∈ S, D.Below (D.ht q.i) v
  wit : ∀ ω, ∀ v ∈ (M.tests ω).wit q.k q.c, D.Below (D.ht q.i) v

def HighGain {j : J} (q : D.SinglePair j) (e : ℝ) : Prop :=
  (e ≤ 0 ∧ ∀ ω, D.hgG (M.tests ω) q.k q.i q.c = 0) ∨
    (e ≤ 211 ∧ ¬D.Represented (D.mark q.k))

theorem high_gain (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : M.EarlyTests q) {e : ℝ} (he : M.HighGain q e) (b : Bool) :
    33/256 + e/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b := by
  have ht := D.height_top g (hh.nz q.k)
  have below : D.Below (D.ht q.i) (D.mark q.k) := fun l hk => ht.1 l (by omega)
  obtain ⟨hZ,hY⟩ := D.hg_hom_pair hh g.complete M.w M.tests M.nonnegative M.unit
    M.descent S.singles S.doubles S.unrep q
  have avg := D.hg_avg_side b hh g.complete M.w M.tests M.nonnegative
    (fun ω => (M.descent ω).toDescentM) (fun ω => (M.descent ω).hopp)
    q (S.upper j q) (S.lower j q) below early.excl early.wit hZ
  have C := D.hg_charge_avg hh g.complete M.w M.tests M.nonnegative q ht hl
    (fun ω => D.hg_opp_low M.w M.tests M.descent S.singles S.doubles S.unrep q.k q.c ω)
  obtain ⟨X,Y⟩ := D.hg_XY_avg M.w M.tests M.nonnegative q (M.accepted hh g S) hY
  unfold gain
  rcases he with ⟨he,hg⟩|⟨he,hu⟩
  · simp only [hg,Nat.cast_zero,zero_div,mul_zero,sum_const_zero] at C
    apply count_shiftP (g₀ := 33/256) he (by norm_num [Signed.T])
    linarith only [avg,C,X,Y]
  let G := fun ω => (D.hgG (M.tests ω) q.k q.i q.c : ℝ)
  have X' : ∑ ω, M.w ω * (9/16 + G ω/8) ≤ D.hgX M.w M.tests q := by
    apply sum_le_sum
    intro ω _
    obtain ⟨hw,hex,hop,hd⟩ := S.unrep q.k q.c hu ω
    exact mul_le_mul_of_nonneg_left (D.hg_X_unrep hh g.complete (M.tests ω) (M.descent ω).hR
      (M.descent ω).toDescentM (M.descent ω).hopp q ht hl hu hw hex hop hd) (M.nonnegative ω)
  have eq : ∑ ω, M.w ω * (9/16 + G ω/8) =
      9/16 + 8 * ∑ ω, M.w ω * (G ω/64) := by
    rw [show (9:ℝ)/16 = ∑ ω, M.w ω * (9/16) by rw [← sum_mul,M.unit,one_mul]]
    conv_lhs =>
      arg 2
      ext ω
      rw [← sum_mul,M.unit,one_mul]
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq] at X'
  apply count_shiftP (g₀ := 39/256) he (by norm_num [Signed.T])
  have Y := M.sharpY hh g S q hu
  unfold G at X'
  linarith only [avg,X',Y,C]

def GainCase {j : J} (q : D.SinglePair j) (e : ℝ) : Prop :=
  (D.ht q.i ≤ D.height (D.mark q.k) ∧ LowGain q e) ∨
    (D.height (D.mark q.k) < D.ht q.i ∧ M.EarlyTests q ∧ M.HighGain q e)

theorem gain_case (hh : D.Distinct) (g : D.Regular) (S : M.Shapes) {j : J}
    (q : D.SinglePair j) {e : ℝ} (he : M.GainCase q e) (b : Bool) :
    33/256 + e/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b := by
  rcases he with ⟨hl,h⟩|⟨hl,early,h⟩
  · exact M.low_gain hh g S q hl h b
  exact M.high_gain hh g S q hl early h b

def LossCase {j : J} (q : D.SinglePair j) (τ : ℝ) : Prop :=
  τ ≤ 0 ∨ (D.ht q.i ≤ D.height (D.mark q.k) ∧ D.Represented (D.mark q.i) ∧ τ ≤ 112)

theorem loss_case (hh : D.Distinct) (g : D.Regular) (S : M.Shapes) {j : J}
    (q : D.SinglePair j) {τ : ℝ} (he : LossCase q τ) :
    M.loss j ≤ ((Profile.single q).rates.c:ℝ) - τ/(4*16384*(Signed.T:ℝ)) := by
  have base := M.loss_bound hh g j (Profile.single q).calibrated
  have hT : (0:ℝ) ≤ 4*16384*(Signed.T:ℝ) := by norm_num [Signed.T]
  rcases he with he|⟨hl,hr,he⟩
  · have hv := div_nonpos_of_nonpos_of_nonneg he hT
    linarith only [base,hv]
  rw [(Profile.single q).calibrated.reserve,ite_eq_right q.single]
  exact (M.count112 hh g S q hl hr).trans
    (sub_le_sub_left (div_le_div_of_nonneg_right he hT) _)

end Reservations.Selection.System.SelectiveScan
