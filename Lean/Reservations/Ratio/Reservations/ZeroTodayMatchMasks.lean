import Reservations.ZeroTodayMatch

/-!
# §13. Testing intersections below the upper pivot

A partial assignment on the lower rows extends at the two fresh
pivots. The lower pair is always compatible. For the higher pair
and both crossings this reduces the mask question to the indicated
three or four lower zero tests.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M u v c : J} {p q a b d e : Bool}

theorem extend_pivots (top : D.Top (D.ht M) (D.mark j))
    (first : D.Top (D.ht u) (remRow D j M p))
    (second : D.Below (D.ht u) (remRow D j M (!p)))
    (x : Mask A) (on : x (remRow D j M (!p)) ≠ 0) :
    ∃ y : Mask A, y (D.mark j) = 0 ∧ y (D.mark M) = 0 ∧
      y (remRow D j M p) ≠ 0 ∧ y (remRow D j M (!p)) ≠ 0 ∧
      ∀ z,D.Below (D.ht u) z → y z = x z := by
  have lo := D.lower_top first (D.translate M top p)
  let r := remRow D j M p
  let t := remRow D j M (!p)
  let w : Mask A := x + (x r + x t) • D.test (D.ht u)
  let y : Mask A := w + w (D.mark j) • D.test (D.ht M)
  have kept (z) (h : D.Below (D.ht u) z) : y z = x z := by
    simp [y,w,LinearMap.add_apply,LinearMap.smul_apply,h _ le_rfl,h _ lo.le]
  have right : y t = x t := kept _ second
  have left : y r = x t := by
    have off : D.test (D.ht M) r = 0 := D.translate M top p _ le_rfl
    have hi : D.test (D.ht u) r = 1 := first.2
    simp only [y,w,LinearMap.add_apply,LinearMap.smul_apply,off,hi,mul_zero,smul_eq_mul,
      mul_one,add_zero,←add_assoc,double_zero,zero_add]
  refine ⟨y,?_,?_,by change y r ≠ 0; rw [left];exact on,
    by change y t ≠ 0; rw [right];exact on,kept⟩
  · simp only [y,LinearMap.add_apply,LinearMap.smul_apply,top.2,smul_eq_mul,mul_one,double_zero]
  rw [←rem_sum D j M p,map_add,left,right,double_zero]

theorem compatible_of_mask (top : D.Top (D.ht M) (D.mark j))
    (A₀ : Arm D j M p) (B : Arm D j M q) {e : Bool} (C : Arm D j M e)
    (low : D.Below (D.ht A₀.u) (remRow D j M (!p)))
    (lb : D.ht B.u ≤ D.ht A₀.u) (lc : D.ht C.u ≤ D.ht A₀.u)
    (x : Mask A) (on : x (remRow D j M (!p)) ≠ 0)
    (bu : x (D.mark B.u) = 0) (bt : x (D.mark B.t) = 0)
    (cu : x (D.mark C.u) = 0) (ct : x (D.mark C.t) = 0) :
    compatible B C := by
  obtain ⟨y,hj,hm,first,second,keep⟩ := extend_pivots top (arm_top A₀) low x on
  have act (d : Bool) : y (remRow D j M d) ≠ 0 := by
    by_cases h : d = p
    · exact h.symm ▸ first
    exact (bool_neP h).symm ▸ second
  have off {i} (l : D.ht i ≤ D.ht A₀.u) (e : x (D.mark i) = 0) : y (D.mark i) = 0 :=
    (keep _ (fun _ h => D.mark_lower i _ (l.trans h))).trans e
  exact ⟨y,hj,⟨hm,off lb bu,off (B.lt.le.trans lb) bt,act q⟩,
    ⟨hm,off lc cu,off (C.lt.le.trans lc) ct,act e⟩⟩

def possibleAbove (B C : Arm D j M p) :=
  ∃ x : Mask A, x (remRow D j M (!p)) ≠ 0 ∧
    x (D.mark B.u) = 0 ∧ x (D.mark B.t) = 0 ∧ x (D.mark C.t) = 0

def possibleAcross (B : Arm D j M p) (W : Arm D j M (!p)) :=
  ∃ x : Mask A, x (remRow D j M (!p)) ≠ 0 ∧
    x (D.mark B.u) = 0 ∧ x (D.mark B.t) = 0 ∧ x (D.mark W.u) = 0 ∧ x (D.mark W.t) = 0

theorem mask_cross (top : D.Top (D.ht M) (D.mark j))
    (B : Arm D j M p) (W : Arm D j M (!p))
    (lt : D.ht W.u < D.ht B.u)
    (h : possibleAcross B W) : compatible B W := by
  obtain ⟨x,on,b,c,d,e⟩ := h
  exact compatible_of_mask top B B W (fun _ l => (arm_top W).1 _ (lt.trans_le l))
    le_rfl lt.le x on b c d e

theorem mask_rate (reg : D.Regular) (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j)) (no : ¬complementary D j)
    (low : D.height (remRow D j M (!p)) < D.height (remRow D j M p))
    (B C : Arm D j M p) (W X : Arm D j M (!p)) (bc : B.t ≠ C.t) (wx : W.t ≠ X.t)
    (h : possibleAbove B C)
    (cross : possibleAcross B W ∧ possibleAcross C X ∨ possibleAcross B X ∧ possibleAcross C W) :
    tripleRate D j ≤ 13/32 := by
  have lt (W : Arm D j M (!p)) (B : Arm D j M p) : D.ht W.u < D.ht B.u := by
    rw [arm_height reg hh W,arm_height reg hh B];exact low
  have lo : D.Below (D.ht B.u) (remRow D j M (!p)) :=
    fun _ l => (arm_top W).1 _ ((lt W B).trans_le l)
  apply rate_matching reg hh top no low B C W X bc wx
  · obtain ⟨x,on,bu,bt,ct⟩ := h
    exact compatible_of_mask top B B C lo le_rfl (congrArg D.ht (C.same_top B)).le x on
      bu bt (by rw [C.same_top B]; exact bu) ct
  · have topW := arm_top W
    have eq := congrArg D.ht (X.same_top W)
    exact compatible_of_mask top B W X lo (lt W B).le (lt X B).le (D.test (D.ht W.u))
      (by rw [topW.2];exact one_ne_zero) (D.mark_lower _ _ le_rfl) (D.mark_lower _ _ W.lt.le)
      (D.mark_lower _ _ eq.le) (D.mark_lower _ _ (X.lt.le.trans eq.le))
  rcases cross with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨mask_cross top B W (lt W B) l,mask_cross top C X (lt X C) r⟩
  exact .inr ⟨mask_cross top B X (lt X B) l,mask_cross top C W (lt W C) r⟩

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.mask_rate
