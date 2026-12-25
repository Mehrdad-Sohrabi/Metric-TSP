import CloudThirdQuartic
import CloudThirdJoint

/-! Exact local character budgets for any surrogate loss bounded by
the initial estimator after deducting its single tail allowance.
The algebra follows Cubic and Quartic, with L independent of the
true distribution of the selected span. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def Within (j : J) (L : ℝ) : Prop :=
  0 ≤ L ∧ 4*L ≤ max 0 (4*D.collapseThird 0 0 (fun _ => false) 3 [j] (D.mark j) - tailCost)

def debitAt (j : J) (L : ℝ) := 8*L-D.c (D.mark j)
def pairAt (j : J) (L : ℝ) := D.c (D.mark j) + D.bias j * D.debitAt j L
def NewBudget (j : J) (L b d : ℝ) : Prop := D.debitAt j L ≤ b ∧ D.pairAt j L ≤ d

variable {L : ℝ}

theorem limit_capped {j : J} (h : D.Within j L) {B : ℝ} (hb : 0 ≤ B)
    (hc : D.capped 3 [j] (D.mark j) B) : 4*L ≤ B :=
  h.2.trans (max_le hb (sub_le_iff_le_add.mpr hc))

theorem triple_limit (hh : D.Distinct) (complete : D.Coordinates)
    (j i l : J) (b d : Bool) (hlt : D.ht l < D.ht i) (hw : D.Within j L)
    (ha : D.mark j = D.value i b+D.value l d) : 4*D.debitAt j L ≤ 1+D.X i l d := by
  have he : D.mark j+D.value i b = D.value l d := by rw [ha,add_right_comm,double_zero,zero_add]
  have hl := D.limit_capped hw (D.chances_nonneg _)
    (D.capped_repr complete (D.repr_top b d hlt ha) (hh.sep j) b d he)
  simp only [chances,event,one_mul] at hl
  have h := D.triple_formula i l b d hlt ha
  unfold debitAt X
  linarith only [hl,h]

theorem low_limit (hh : D.Distinct) (complete : D.Coordinates)
    (j i l : J) (b d : Bool) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b+D.value l d)
    (hw : D.Within j L) (hlow : D.Below (D.ht l) (D.mark i)) :
    D.NewBudget j L b₁ D₁ := by
  have hri : D.Represented (D.mark j) := ⟨i,l,b,d,hlt,ha⟩
  have hzj : D.bias j = sig := ite_eq_left hri
  have hi := (D.mark_bounds hh complete i).2
  have hl := (D.mark_bounds hh complete l).2
  have hne : D.mark i+D.mark l ≠ 0 := by
    intro e
    have h : i = l := hh.inj (add_right_cancel (e.trans (double_zero _).symm))
    exact hlt.ne (congrArg D.ht h.symm)
  obtain ⟨k,hk⟩ := complete _ hne
  have hlow' : D.Below (D.ht l) (D.mark i+D.mark l) := by
    intro t h
    rw [map_add,hlow t h,D.mark_lower l t h,zero_add]
  have ht := (D.weak (D.character_bounds hh complete k
    ((D.lower_top hk hlow').trans (D.bound l)) hk)).2
  obtain ⟨e₁,e₂⟩ := D.low_formula i l b d hlt hlow ha
  have hA := D.triple_limit hh complete j i l b d hlt hw ha
  rw [X,e₁,sub_self,mul_zero,add_zero] at hA
  unfold NewBudget
  rw [pairAt,hzj]
  by_cases h₁ : D.Represented (D.mark i) <;> by_cases h₂ : D.Represented (D.mark l) <;>
    simp only [bias,capL,h₁,h₂,↓reduceIte] at hi hl e₂ <;>
    norm_num [b₁,D₁,sig,q,lowQ,eta] at hi hl ht e₂ ⊢ <;>
    constructor <;> linarith only [hi,hl,ht,hA,e₂]

theorem four_limit (hh : D.Distinct) (complete : D.Coordinates) (j i : J)
    (ht : D.Top (D.ht i) (D.mark j)) (hr : ¬D.Represented (D.mark j))
    (hw : D.Within j L) (hno : ¬D.special j i) : D.NewBudget j L b₀ D₀ := by
  obtain ⟨h₁,h₂⟩ := D.mark_bounds hh complete j
  rw [capL,ite_eq_right hr] at h₂
  have h := D.limit_capped hw (by norm_num [four,eta]) (D.capped_four hh complete j i ht hr hno)
  unfold NewBudget
  rw [pairAt,bias,ite_eq_right hr]
  unfold debitAt
  norm_num [four,u,highS,sig,lowQ,b₀,D₀,q,eta] at h₁ h₂ h ⊢
  constructor <;> linarith only [h₁,h₂,h]

theorem special_limit (hh : D.Distinct) (complete : D.Coordinates) (j i : J)
    (ht : D.Top (D.ht i) (D.mark j)) (hr : ¬D.Represented (D.mark j))
    (hw₀ : D.Within j L) (h : D.special j i) : D.NewBudget j L b₀ D₀ := by
  obtain ⟨s,k,l,b,d,hk,hl,ha,he⟩ := h
  have hb : D.mark j+D.value i (!s) = D.value k (!b)+D.value l (!d) := by
    rw [← D.mark_partner i s,← add_assoc,ha,he,add_add_add_comm,
      D.mark_partner,D.mark_partner]
  obtain ⟨e₁,e₂⟩ := D.special_character j i k l s b d hk hl ht ha hb
  have ht' := D.add_lower_top ht (b := D.mark k) (fun m h => D.mark_lower k m (hk.le.trans h))
  have hL := D.limit_capped hw₀ (D.chances_nonneg _)
    (D.capped_special hh complete j i k l s b d hk hl ht hr ha hb)
  simp only [chances,event,one_mul] at hL
  have hm := D.miss_product (D.mark j) (D.mark i) (D.mark k)
  rw [D.shifted_mark i ht',D.shifted_mark i ht,e₁,
    show D.mark i + D.mark k = D.mark l by rw [he,add_right_comm,double_zero,zero_add]] at hm
  have hA : D.debitAt j L ≤ (1+D.c (D.mark i)+D.c (D.mark k)+D.c (D.mark l))/4 := by
    unfold debitAt
    linarith only [hL,hm]
  have hi := D.mark_upper hh complete i
  have hu := D.mark_upper hh complete k
  have hv := D.mark_upper hh complete l
  have hw := (D.mark_bounds hh complete l).1
  have h₁ := (D.weak (D.mark_value_bounds hh complete k l d)).2
  have h₂ := (D.weak (D.mark_value_bounds hh complete k l (!d))).2
  constructor
  · unfold b₀
    linarith only [hA,hi,hu,hv]
  · rw [pairAt,bias,ite_eq_right hr]
    norm_num [D₀,b₀,q,u,eta,sig,highS] at hi hu hv hw h₁ h₂ ⊢
    rcases D.bias_cases i with zi|zi <;> rcases D.bias_cases k with zk|zk <;>
      rcases D.bias_cases l with zl|zl <;> rw [zi,zk,zl] at e₂ <;>
      norm_num [q,sig] at e₂ <;> linarith only [e₂,hi,hu,hv,hw,h₁,h₂,hA]

theorem double_limit (hh : D.Distinct) (complete : D.Coordinates) (j i k l : J)
    (hL : D.Within j L) (b d e : Bool) (hk : D.ht k < D.ht i) (hl : D.ht l < D.ht i)
    (h₁ : D.mark j = D.value i b + D.value k d)
    (h₂ : D.mark j = D.value i (!b) + D.value l e) :
    D.NewBudget j L b₃ D₃ := by
  have ht := D.repr_top b d hk h₁
  have t₁ : D.mark j + D.value i b = D.value k d := by
    rw [h₁,add_right_comm,double_zero,zero_add]
  have t₂ : D.mark j + D.value i (!b) = D.value l e := by
    rw [h₂,add_right_comm,double_zero,zero_add]
  have hri := D.both_slots hh ht b t₁ t₂
  have hrj : D.Represented (D.mark j) := ⟨i,k,b,d,hk,h₁⟩
  have hzi : D.bias i = sig := ite_eq_left hri
  have hzj : D.bias j = sig := ite_eq_left hrj
  have he : D.c (D.mark j) = -(D.bias i)/2 *
      (D.c (D.mark j + D.value i b) + D.c (D.mark j + D.value i (!b))) :=
    D.coeff_step' D.bias i ht b
  rw [t₁,t₂,hzi] at he
  have hi : D.c (D.mark j) ≤ eta := by
    simpa only [capL,hrj,↓reduceIte] using (D.mark_bounds hh complete j).2
  have lo : sig^2/2 ≤ D.c (D.mark j) := by
    have hu := (D.slot_character_bounds hh complete k d).2
    have hv := (D.slot_character_bounds hh complete l e).2
    unfold sig at *
    linarith only [he,hu,hv]
  have hzero : L = 0 := by
    have hu := D.limit_capped hL le_rfl (D.capped_double ht (hh.sep j) b
      (fun hs => hs k d t₁) (fun hs => hs l e t₂))
    linarith only [hL.1,hu]
  constructor
  · rw [debitAt,hzero,b₃]
    linarith only [lo]
  · rw [pairAt,debitAt,hzero,hzj,D₃]
    unfold sig
    linarith only [hi]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.special_limit
