import Reservations.PaperSelective

/-!
# The 112-count exclusion for a singly represented mark in §13

With the upper mask bit still fresh, the lower witness controls the loss.
A represented lower witness suffers a conditional exclusion of at least
51/256. This follows from the two witness exclusions and the opposite
mask estimate, or from the stronger double gain.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1600000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

structure Shapes : Prop where
  singles : ∀ j b, ¬D.Double j → D.Represented (D.mark j) →
    ∃ q : D.SinglePair j, ∀ ω, D.SingleShapesP (M.tests ω) q b
  doubles : ∀ j b, D.Double j → ∃ h : D.Doubled j, D.DoubleTableP h M.w M.tests b
  unrep : ∀ j b, ¬D.Represented (D.mark j) → ∀ ω, D.UnrepShapesP (M.descent ω) j b
  upper : ∀ j (q : D.SinglePair j) ω, ({D.value q.k q.c} : Finset A) ∈ (M.tests ω).excl j
  lower : ∀ j (q : D.SinglePair j) ω, ({D.value q.i q.b} : Finset A) ∈ (M.tests ω).excl j
  witness : ∀ j (h : D.Doubled j) b, D.DoubleGainCfgPE h b M.w M.tests

def picked (j : J) (b : Bool) := ∑ ω, M.w ω * D.pickedR (D.paperRule (M.tests ω)) j b

theorem gain_eq (j : J) (b : Bool) : M.gain j b = 1 - 2*M.loss j - 4*M.picked j b := by
  unfold gain gainRb loss picked
  simp only [mul_sub,mul_one,sum_sub_distrib,M.unit,mul_sum]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro ω _
    ring
  apply sum_congr rfl
  intro ω _
  ring

theorem accepted (hh : D.Distinct) (g : D.Regular) (S : M.Shapes) :
    D.AcceptAllP M.w M.tests :=
  D.acceptAll_ofP hh g.complete M.w M.tests M.nonnegative M.unit M.descent
    S.singles S.doubles S.unrep

theorem accepted_unrep (hh : D.Distinct) (g : D.Regular) (S : M.Shapes) :
    D.AcceptUnrepP M.w M.tests :=
  D.acceptUnrep_ofP hh g.complete M.w M.tests M.nonnegative M.unit M.descent S.unrep

theorem single_blocked (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) : 2*M.loss j + 3/64 ≤ M.picked q.i q.b := by
  have hp := D.homAll_descP hh g.complete M.w M.tests M.nonnegative M.unit M.descent
    S.singles S.doubles S.unrep q.i q.b (D.mark_below q.k) (hh.nz q.k)
    (fun he => q.earlier.ne (congrArg D.ht (hh.inj he).symm))
  let blocked := fun ω => D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
    D.massR (D.paperRule (M.tests ω)) x (D.value q.i q.b))
  have hS := samples_pos (J := J)
  have cost (ω) : 2 * D.collapseR (D.paperRule (M.tests ω)) j + blocked ω / samples J ≤
      D.pickedR (D.paperRule (M.tests ω)) q.i q.b := by
    let P := M.descent ω
    let T' := M.tests ω
    have ha := q.pair.trans (add_comm _ _)
    have hr : D.value q.k q.c + D.value q.i q.b ∈ P.H := ha ▸ P.marks j
    have ht : D.Top (D.ht q.k) (D.mark j) := D.repr_top q.c q.b q.earlier ha
    have he : D.E 0 (fun x => 2*D.massR (D.paperRule T') x (D.mark j)) ≤
        D.E 0 (fun x => miss (D.mark q.k) x * D.massR (D.paperRule T') x (D.value q.i q.b)) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      rw [ha]
      exact D.mass_productM x P.toDescentM T' P.hopp q.c q.b q.earlier hr
    rw [D.E_mul] at he
    unfold collapseR lossR pickedR blocked
    rw [D.fair_draw ht (D.bound q.k) (D.earlier_massR _ q.k ht)]
    simp only [sub_mul,one_mul,D.E_sub]
    unfold T' at he
    field_simp
    linarith only [he]
  have cost' : 2*M.loss j + (∑ ω, M.w ω * blocked ω) / samples J ≤ M.picked q.i q.b := by
    rw [loss,mul_sum,sum_div,←sum_add_distrib]
    apply sum_le_sum
    intro ω _
    rw [mul_left_comm, mul_div_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (cost ω) (M.nonnegative ω)
  have lower : 3/64 ≤ (∑ ω, M.w ω * blocked ω) / samples J := by
    apply (le_div_iff₀ hS).mpr
    change 3 * samples J ≤ 64 * ∑ ω, M.w ω * blocked ω at hp
    linarith only [hp]
  linarith only [cost',lower]

theorem witness_gain (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (b : Bool) :
    M.picked q.k q.c + M.picked q.i q.b - 3*M.loss j ≤ M.gain j b := by
  rw [picked,picked,loss,mul_sum,←sum_add_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro ω _
  have h := D.witness_gainRE hh g.complete (M.tests ω) b q.earlier (q.pair.trans (add_comm _ _))
    (S.upper j q ω) (S.lower j q ω)
  linarith only [mul_le_mul_of_nonneg_left h (M.nonnegative ω)]

theorem double_gain (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (p : D.Doubled j) (b : Bool) : 60/256 ≤ M.gain j b :=
  D.gain_double_mixPE hh g.complete M.w M.tests M.nonnegative
    (fun ω => (M.descent ω).toDescentM) (fun ω => (M.descent ω).hopp)
    (M.accepted hh g S) p b (S.witness j p b)

theorem represented_blocked (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (hr : D.Represented (D.mark j)) (b : Bool) : M.picked j b ≤ 205/1024 := by
  by_cases hd : D.Double j
  · obtain ⟨p⟩ := D.doubled hh hd
    linarith only [M.double_gain hh g S p b,M.gain_eq j b,M.loss_nonneg j]
  obtain ⟨q,-⟩ := S.singles j b hd hr
  have ha : 15/128 ≤ M.picked q.i q.b := M.accepted hh g S q.i q.b
  have hp : 15/128 ≤ M.picked q.k q.c := M.accepted hh g S q.k q.c
  linarith only [M.gain_eq j b,M.witness_gain hh g S q b,M.single_blocked hh g S q,ha,hp]

theorem low_loss (hh : D.Distinct) (g : D.Regular) {j : J} (q : D.SinglePair j)
    (hl : D.ht q.i ≤ D.height (D.mark q.k)) : 4*M.loss j ≤ M.picked q.i q.b := by
  rw [loss,mul_sum]
  apply sum_le_sum
  intro ω _
  let P := M.descent ω
  have h := D.collapse_lowP (M.tests ω) P.toDescentM P.hopp q (D.height_top g (hh.nz q.k)) hl
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (M.nonnegative ω)

theorem count112 (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.ht q.i ≤ D.height (D.mark q.k))
    (hr : D.Represented (D.mark q.i)) :
    M.loss j ≤ 1/16 - 112/(4*16384*(Signed.T:ℝ)) := by
  have h := M.represented_blocked hh g S hr q.b
  norm_num [Signed.T]
  linarith only [h,M.low_loss hh g q hl]

end Reservations.Selection.System.SelectiveScan
