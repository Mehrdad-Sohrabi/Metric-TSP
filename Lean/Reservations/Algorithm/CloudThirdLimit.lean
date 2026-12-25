import CloudThirdBet

/-! Initial bounds for the conditional collapse estimates. The tail
allowance is incorporated before applying the exact character budgets. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def capped (d : ℕ) (js : List J) (a : A) (B : ℝ) : Prop :=
  4*D.collapseThird 0 0 (fun _ => false) d js a ≤ B + tailCost

def chances (js : List J) := D.E D.bias (fun x => D.event x js)

variable {d : ℕ} {js : List J} {a : A} {i l : J} {B : ℝ}

theorem capped_mono {C : ℝ} (h : D.capped d js a B) (he : B ≤ C) :
    D.capped d js a C := h.trans (add_le_add_left he _)

theorem chances_nonneg (js : List J) : 0 ≤ D.chances js := by
  rw [chances,← D.E_const D.bias 0]
  apply D.ev_mono D.bias D.bias_range
  exact fun x => D.event_nonneg x js

theorem chances_cons (i : J) (js : List J) : D.chances (i::js) ≤ D.chances js := by
  apply D.ev_mono D.bias D.bias_range
  intro x
  rw [event]
  exact mul_le_of_le_one_right (D.event_nonneg _ _) (miss_bounds _ _).2

theorem capped_owner (hc : D.Coordinates) {k : ℕ} (ha : D.Below k a) (hn : a ≠ 0)
    (hB : 0 ≤ B) (bound : ∀ i, D.ht i < k → D.Top (D.ht i) a → D.capped d js a B) :
    D.capped d js a B := by
  cases ho : D.markedLead a with
  | none =>
    rw [capped,D.collapse_unmarked _ _ _ _ _ hc (Nat.zero_le _) hn ho]
    unfold tailCost
    linarith only [hB]
  | some i =>
    have ht := (D.markedLead_eq _ _).mp ho
    exact bound i (D.lower_top ht ha) ht

theorem initial_split (ht : D.Top (D.ht i) a) (hs : D.Nonslot a) (b : Bool) :
    D.collapseThird 0 0 (fun _ => false) (d+1) js a = 1/2 *
      (D.trim a i b (D.collapseThird 0 0 (fun _ => false) d (i::js) (a+D.value i b)) +
       D.trim a i (!b) (D.collapseThird 0 0 (fun _ => false) d (i::js) (a+D.value i (!b)))) := by
  rw [D.collapse_more _ _ _ _ _ ht (Nat.zero_le _) hs]
  cases b
  · rw [Bool.not_false,add_comm]
  rfl

theorem capped_repr (hc : D.Coordinates) (ht : D.Top (D.ht i) a) (hs : D.Nonslot a)
    (b z : Bool) (he : a + D.value i b = D.value l z) :
    D.capped (d+1) js a (D.chances (l::i::js)) := by
  have hn : ¬D.Nonslot (D.value l z) := fun h => h l z rfl
  rw [capped,D.initial_split ht hs b,trim,trim,Bool.not_not,he,ite_eq_right hn,
    D.collapse_slot _ _ _ d _ (D.top l z) (Nat.zero_le _) hn]
  have h := D.indicator_start hc (l::i::js)
  unfold chances
  split
  · linarith only [h]
  have hi := D.chances_nonneg (l::i::js)
  unfold chances at hi
  unfold tailCost
  linarith only [hi]

theorem capped_double (ht : D.Top (D.ht i) a) (hs : D.Nonslot a)
    (b : Bool) (h : ¬D.Nonslot (a+D.value i b))
    (h' : ¬D.Nonslot (a+D.value i (!b))) :
    D.capped (d+1) js a 0 := by
  rw [capped,D.initial_split ht hs b,trim,trim,Bool.not_not,ite_eq_right h,ite_eq_right h']
  norm_num [tailCost]

theorem capped_children (hc : D.Coordinates) (ht : D.Top (D.ht i) a)
    (hs : D.Nonslot a) (hr : ¬ D.Represented a) (hB : 0 ≤ B)
    (bound : ∀ b k, D.ht k < D.ht i → D.Top (D.ht k) (a+D.value i b) →
      D.Nonslot (a+D.value i b) → D.capped d (i::js) (a+D.value i b) B) :
    D.capped (d+1) js a B := by
  have ns (b : Bool) : D.Nonslot (a + D.value i b) := fun l z he =>
    hr ((D.represented_iff ht).mpr ⟨b,l,z,he⟩)
  have he (b : Bool) : D.capped d (i::js) (a+D.value i b) B := by
    apply D.capped_owner hc (D.translate i ht b) (D.translate_ne hs i b) hB
    exact fun k hk htop => bound b k hk htop (ns b)
  rw [capped,D.collapse_more _ _ _ _ _ ht (Nat.zero_le _) hs,trim,trim,ite_eq_left (ns _),
    ite_eq_left (ns _)]
  unfold capped at he
  linarith only [he true,he false]

theorem capped_simple (hc : D.Coordinates) (ht : D.Top (D.ht i) a)
    (hs : D.Nonslot a) : D.capped d js a (D.chances (i::js)) := by
  induction d generalizing js a i with
  | zero =>
    rw [capped,D.collapse_base _ _ _ _ ht (Nat.zero_le _) hs]
    have h := mul_le_mul_of_nonneg_right (D.gate_initial 0 (fun _ => false) a i hs)
      (D.indicator_nonneg 0 0 (i::js))
    unfold chances
    linarith only [h,D.indicator_start hc (i::js)]
  | succ d ih =>
    by_cases hr : D.Represented a
    · obtain ⟨b,l,z,he⟩ := (D.represented_iff ht).mp hr
      exact D.capped_mono (D.capped_repr hc ht hs b z he) (D.chances_cons _ _)
    apply D.capped_children hc ht hs hr (D.chances_nonneg _)
    intro b k _ htop hns
    exact D.capped_mono (ih htop hns) (D.chances_cons _ _)

theorem capped_refined (hc : D.Coordinates) (ht : D.Top (D.ht i) a)
    (hs : D.Nonslot a) (hB : 0 ≤ B)
    (bound : ∀ k, D.ht k < D.ht i → D.chances (k::i::js) ≤ B) :
    D.capped (d+1) js a B := by
  by_cases hr : D.Represented a
  · obtain ⟨b,l,z,he⟩ := (D.represented_iff ht).mp hr
    exact D.capped_mono (D.capped_repr hc ht hs b z he) (bound l (D.repr_from ht b z he).2)
  apply D.capped_children hc ht hs hr hB
  intro b k hk htop hns
  exact D.capped_mono (D.capped_simple hc htop hns) (bound k hk)
end Reservations.Selection.System
#print axioms Reservations.Selection.System.capped_refined
