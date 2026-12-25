import CloudThirdCredit

/-! Joint owner loss, before the mark is exposed, between the mark
and the two slots, and after the slots have been processed. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def slotCharge (j : J) (r t : ℝ) := (1-D.bias j)*(max r 0 + max t 0)/4
def residual (h : Hint J) (w c : ℝ) := max (w-2*factor h*c) 0

variable (k : ℕ) (x : Mask A) (s : J → Bool) (j : J)

def rowLoss (a : A) := miss a x * ind (a ∈ D.L x s k)

def actualLoss (w r t : ℝ) :=
  w*D.rowLoss k x s (D.mark j) +
    max r 0 * D.rowLoss k x s (D.value j true) +
    max t 0 * D.rowLoss k x s (D.value j false)

def middleLoss (w c : ℝ) :=
  miss (D.mark j) x * (w*D.paid k x s j + c*D.acceptedNow k x s j)

def earlyLoss (h : Hint J) (w c : ℝ) :=
  c * D.indicator k x [j] + residual h w c * D.collapseThird k x s 3 [j] (D.mark j) +
    c * D.rebate k x s h

def jointLoss (h : Hint J) (w r t : ℝ) :=
  if D.ht j < k then D.actualLoss k x s j w r t
  else if D.Below k (D.mark j) then D.middleLoss k x s j w (D.slotCharge j r t)
  else D.earlyLoss k x s j h w (D.slotCharge j r t)

theorem slotCharge_nonneg (r t : ℝ) : 0 ≤ D.slotCharge j r t :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr (D.bias_range j).2)
    (add_nonneg (le_max_right _ _) (le_max_right _ _))) (by norm_num)

theorem rowLoss_known {a : A} (ha : D.Below k a) :
    D.toss k x s (fun y t => D.rowLoss (k+1) y t a) = D.rowLoss k x s a := by
  have e : D.Next k x (x+D.test k) := .inr rfl
  have hw : D.L x (D.turn k s) k = D.L x s k := by simp only [L,D.turn_run]
  simp only [toss,change,rowLoss,D.earlier_miss ha k le_rfl,D.next_lanes k x _ e,
    D.stable x _ ha (Nat.le_succ k),hw]
  ring

theorem rowLoss_slot (b : Bool) :
    D.toss (D.ht j) x s (fun y t => D.rowLoss (D.ht j+1) y t (D.value j b)) =
      (1-D.bias j)/4 * miss (D.mark j) x * D.acceptedNow (D.ht j) x s j := by
  have h (y : Mask A) (hy : D.Next (D.ht j) x y) :
      D.rowLoss (D.ht j+1) y s (D.value j b) +
      D.rowLoss (D.ht j+1) y (flip j s) (D.value j b) =
        miss (D.value j b) y * miss (D.mark j) y * D.acceptedNow (D.ht j) x s j := by
    rw [rowLoss,rowLoss,D.next_lanes _ x _ hy,D.next_lanes _ x _ hy,← mul_add,
      ← D.stable x s (D.top j b).1 (D.bound j),
      ← D.stable x (flip j s) (D.top j b).1 (D.bound j)]
    have hp := D.slot_paired x s j b
    unfold Falls at hp
    rw [hp,Allowed,ind_and,mul_assoc]
    simp only [miss,D.next_apply _ x hy (D.mark_lower j),acceptedNow]
  rw [toss,change,D.turn_eq,h x (.inl rfl),h _ (.inr rfl)]
  have e := D.marked_step D.bias j b x
  unfold change at e
  linarith only [congrArg (· * D.acceptedNow (D.ht j) x s j) e]

theorem actual_toss (w r t : ℝ) (hk : D.ht j < k) :
    D.toss k x s (fun y u => D.actualLoss (k+1) y u j w r t) =
      D.actualLoss k x s j w r t := by
  have hb (b : Bool) : D.Below k (D.value j b) := fun m hm => (D.top j b).1 _ (hk.trans_le hm)
  have ha : D.Below k (D.mark j) := fun m hm => D.mark_lower j _ (hk.le.trans hm)
  simp only [actualLoss,D.toss_add,D.toss_mul,D.rowLoss_known k x s ha,
    D.rowLoss_known k x s (hb true),D.rowLoss_known k x s (hb false)]

theorem actual_switch (w r t : ℝ) :
    D.toss (D.ht j) x s (fun y u => D.actualLoss (D.ht j+1) y u j w r t) =
      D.middleLoss (D.ht j) x s j w (D.slotCharge j r t) := by
  simp only [actualLoss,D.toss_add,D.toss_mul,D.rowLoss_known _ x s (D.mark_lower j),
    D.rowLoss_slot x s j,middleLoss,slotCharge]
  unfold rowLoss paid
  ring

theorem middle_draw (w c : ℝ) :
    D.toss k x s (fun y t => D.middleLoss (k+1) y t j w c) =
    D.change D.bias k (miss (D.mark j)) x *
      (w*(D.paid (k+1) x s j + D.paid (k+1) x (D.turn k s) j)/2 +
       c*(D.acceptedNow (k+1) x s j + D.acceptedNow (k+1) x (D.turn k s) j)/2) := by
  have he : D.Next k x (x+D.test k) := .inr rfl
  simp only [toss,change,middleLoss,paid,acceptedNow,D.next_lanes k x _ he,D.next_run k x _ he]
  ring

theorem accepted_mono :
    D.acceptedNow (k+1) x s j ≤ D.acceptedNow k x s j := by
  apply ind_imp
  intro h
  exact ⟨fun h' => h.1 (D.L_mono x s (Nat.le_succ _) h'),
    fun i h' => h.2 i (D.L_mono x s (Nat.le_succ _) h')⟩

theorem middle_toss (w c : ℝ) (ha : D.Below k (D.mark j)) (hc : 0 ≤ c) :
    D.toss k x s (fun y t => D.middleLoss (k+1) y t j w c) ≤ D.middleLoss k x s j w c := by
  have hp (t : J → Bool) : D.paid (k+1) x t j = D.paid k x t j := by
    rw [paid,paid,D.stable _ _ ha (Nat.le_succ k)]
  have he : D.paid k x (D.turn k s) j = D.paid k x s j := by simp only [paid,L,D.turn_run]
  have hw := D.accepted_mono k x (D.turn k s) j
  rw [show D.acceptedNow k x (D.turn k s) j = D.acceptedNow k x s j by
    simp only [acceptedNow,D.turn_run]] at hw
  have hx : D.change D.bias k (miss (D.mark j)) x = miss (D.mark j) x := by
    rw [change,D.earlier_miss ha k le_rfl]
    ring
  rw [middle_draw,middleLoss,hx,hp,hp,he]
  apply mul_le_mul_of_nonneg_left _ (miss_bounds _ _).1
  linarith only [mul_le_mul_of_nonneg_left (add_le_add (D.accepted_mono k x s j) hw) hc]

theorem indicator_single (ha : D.Below k (D.mark j)) :
    D.indicator k x [j] = miss (D.mark j) x := by
  rw [D.indicator_known x [j] (by simpa),event,event,one_mul]

theorem collapse_draw (ha : D.Top k (D.mark j)) :
    D.change D.bias k (miss (D.mark j)) x *
      ((D.paid (k+1) x s j + D.paid (k+1) x (D.turn k s) j)/2) =
      D.toss k x s (fun y t => D.collapseThird (k+1) y t 3 [j] (D.mark j)) := by
  have he : D.Next k x (x+D.test k) := .inr rfl
  have hn : k+1 ≤ D.n := D.lower_top ha (D.mark_below j)
  simp only [toss,change,D.collapse_known _ _ _ 3 _ hn ha.1,
    D.indicator_single _ _ j ha.1,Falls,D.stable _ _ ha.1 hn,D.next_lanes k x _ he,paid]
  ring

theorem middle_switch {h : Hint J} (ha : D.Top k (D.mark j)) (hn : D.mark j ≠ 0)
    (hd : D.Coordinates) (hh : D.advised j h) (w c : ℝ) (hc : 0 ≤ c) :
    D.toss k x s (fun y t => D.middleLoss (k+1) y t j w c) ≤ D.earlyLoss k x s j h w c := by
  let μ := D.change D.bias k (miss (D.mark j)) x
  let p := (D.paid (k+1) x s j + D.paid (k+1) x (D.turn k s) j)/2
  have hμ : 0 ≤ μ := D.change_positive (k:=k) (fun y => (miss_bounds (D.mark j) y).1) x
  have hp : 0 ≤ p := div_nonneg (add_nonneg (ind_nonneg _) (ind_nonneg _)) (by norm_num)
  have h₁ : μ*p ≤ D.collapseThird k x s 3 [j] (D.mark j) := by
    rw [show μ*p = _ from D.collapse_draw k x s j ha]
    exact D.collapse_toss _ _ _ _ _ hd (D.lower_top ha (D.mark_below j)) hn
  have h₂ : μ ≤ D.indicator k x [j] := by
    have hm := D.change_indicator k x [j]
    simp only [D.indicator_single _ _ j ha.1] at hm
    exact hm
  have h₃ := D.rebate_bound k x s ha hh
  have h₄ : (w-2*factor h*c)*(μ*p) ≤ residual h w c*D.collapseThird k x s 3 [j] (D.mark j) :=
    mul_le_mul (le_max_left _ _) h₁ (mul_nonneg hμ hp) (le_max_right _ _)
  rw [middle_draw,earlyLoss]
  dsimp only [μ,p] at h₂ h₃ h₄
  linarith only [h₄,mul_le_mul_of_nonneg_left h₂ hc,mul_le_mul_of_nonneg_left h₃ hc]
attribute [local irreducible] upper indicator collapseThird rebate toss middleLoss actualLoss

theorem early_toss {h : Hint J} (hn : D.mark j ≠ 0) (hk : k < D.n)
    (hd : D.Coordinates) (hh : D.advised j h) (w c : ℝ) (hc : 0 ≤ c) :
    D.toss k x s (fun y t => D.earlyLoss (k+1) y t j h w c) ≤ D.earlyLoss k x s j h w c := by
  simp only [earlyLoss,D.toss_add,D.toss_mul,D.toss_mask]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (D.change_indicator _ _ _) hc)
    (mul_le_mul_of_nonneg_left (D.collapse_toss _ _ _ _ _ hd hk hn) (le_max_right _ _)))
    (mul_le_mul_of_nonneg_left (D.rebate_toss _ _ _ hh hk) hc)

theorem joint_toss {h : Hint J} (hn : D.mark j ≠ 0) (hk : k < D.n)
    (hd : D.Coordinates) (hh : D.advised j h) (w r t : ℝ) :
    D.toss k x s (fun y u => D.jointLoss (k+1) y u j h w r t) ≤ D.jointLoss k x s j h w r t := by
  have hc := D.slotCharge_nonneg j r t
  rcases lt_trichotomy (D.ht j) k with hl|he|hl
  · simp only [jointLoss,ite_eq_left hl,ite_eq_left (Nat.lt_succ_of_lt hl)]
    exact (D.actual_toss _ _ _ _ _ _ _ hl).le
  · subst k
    simp only [jointLoss,ite_eq_left (Nat.lt_succ_self _),ite_eq_right (lt_irrefl _),
      ite_eq_left (D.mark_lower j)]
    exact (D.actual_switch _ _ _ _ _ _).le
  simp only [jointLoss,ite_eq_right hl.asymm,ite_eq_right (show ¬ D.ht j < k+1 by omega)]
  by_cases ha : D.Below k (D.mark j)
  · have he : D.Below (k+1) (D.mark j) := fun l hm => ha _ (by omega)
    simp only [ite_eq_left ha,ite_eq_left he]
    exact D.middle_toss _ _ _ _ _ _ ha hc
  by_cases he : D.Below (k+1) (D.mark j)
  · simp only [ite_eq_right ha,ite_eq_left he]
    exact D.middle_switch _ _ _ _ (Below.step D he ha) hn hd hh _ _ hc
  simp only [ite_eq_right ha,ite_eq_right he]
  exact D.early_toss _ _ _ _ hn hk hd hh _ _ hc
end Reservations.Selection.System
#print axioms Reservations.Selection.System.joint_toss
