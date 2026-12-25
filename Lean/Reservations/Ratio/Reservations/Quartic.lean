import Reservations.Credit

/-!
# Four mask tests for unrepresented marks

The first mark has a pivot above the remaining three. Their six one- and
two-term sums are nonzero by distinctness, leaving one possible dependence.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity
set_option maxHeartbeats 1200000
variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

def four := (1+15*eta)/16

theorem quad_identity (a b c d : A) :
    16*D.E D.bias (fun x => miss a x * miss b x * miss c x * miss d x) =
      1 + D.c b + D.c c + D.c d + D.c (b+c) + D.c (b+d) + D.c (c+d) + D.c (b+(c+d)) +
      D.c a + D.c (a+b) + D.c (a+c) + D.c (a+d) + D.c (a+(b+c)) + D.c (a+(b+d)) +
      D.c (a+(c+d)) + D.c (a+(b+(c+d))) := by
  have h (x : Mask A) :
      16*(miss a x * miss b x * miss c x * miss d x) =
      1 + char b x + char c x + char d x + char (b+c) x + char (b+d) x + char (c+d) x +
      char (b+(c+d)) x + char a x + char (a+b) x + char (a+c) x + char (a+d) x +
      char (a+(b+c)) x + char (a+(b+d)) x + char (a+(c+d)) x + char (a+(b+(c+d))) x := by
    simp only [miss_char,char_add]
    ring
  rw [← D.E_mul,funext h]
  simp only [D.E_add,D.E_const,System.c,coeff]

theorem add_lower_top {a b : A} {k : ℕ} (ha : D.Top k a) (hb : D.Below k b) :
    D.Top k (a+b) := by
  constructor
  · exact D.below_add ha.1 (fun l hl => hb _ (by omega))
  · rw [map_add,ha.2,hb _ le_rfl,add_zero]

theorem quad_bound (hh : D.Distinct) (complete : D.Coordinates)
    (j i k l : J) (ht : D.Top (D.ht i) (D.mark j))
    (hk : D.ht k < D.ht i) (hl : D.ht l < D.ht k)
    (hne : D.mark i ≠ D.mark k + D.mark l) :
    D.E D.bias (fun x => miss (D.mark j) x * miss (D.mark i) x *
        miss (D.mark k) x * miss (D.mark l) x) ≤ four := by
  have hb := D.mark_lower i
  have hc : D.Below (D.ht i) (D.mark k) := fun m h => D.mark_lower k m (by omega)
  have hd : D.Below (D.ht i) (D.mark l) := fun m h => D.mark_lower l m (by omega)
  have hbc := D.below_add hb hc
  have hbd := D.below_add hb hd
  have hcd := D.below_add hc hd
  have hall := D.below_add hb hcd
  have e (a : A) (ha : D.Below (D.ht i) a) : D.c (D.mark j+a) ≤ eta :=
    (D.weak (D.character_bounds hh complete _ (D.bound i) (D.add_lower_top ht ha))).2
  have hne' : D.mark i+(D.mark k + D.mark l) ≠ 0 :=
    fun eq => hne (add_right_cancel (eq.trans (double_zero _).symm))
  have htop := (D.weak (D.all_bounds hh complete
    (fun t h => hall t ((D.bound i).le.trans h)) hne')).2
  have h₁ := (D.weak (D.mark_pair_bounds hh complete hk)).2
  have h₂ := (D.weak (D.mark_pair_bounds hh complete (hl.trans hk))).2
  have h₃ := (D.weak (D.mark_pair_bounds hh complete hl)).2
  unfold four
  linarith only [D.quad_identity (D.mark j) (D.mark i) (D.mark k) (D.mark l),
    D.mark_upper hh complete i,D.mark_upper hh complete k,D.mark_upper hh complete l,
    h₁,h₂,h₃,htop,D.mark_upper hh complete j,e _ hb,e _ hc,e _ hd,e _ hbc,e _ hbd,e _ hcd,e _ hall]

variable [Fintype J]

/-- Weighted (unnormalized) collapse probability, with arbitrary mask
indicators left as a multiplier. -/
def weighted (g : Mask A → ℝ) (a : A) :=
  D.E D.bias (fun x => g x * D.mass x a)

def appendMask (g : Mask A → ℝ) (j : J) := fun x => g x * miss (D.mark j) x

theorem weighted_bound {g : Mask A → ℝ} (hg : ∀ x, 0 ≤ g x)
    {a : A} {j : J} (ht : D.Top (D.ht j) a) (hs : D.Nonslot a)
    (complete : D.Coordinates) :
    4*D.weighted g a ≤ D.E D.bias (D.appendMask g j) * samples J := by
  rw [weighted,← D.E_mul,← D.E_mul']
  apply D.ev_mono D.bias D.bias_range
  intro x
  have hc : 4*D.mass x a ≤ miss (D.mark j) x * samples J :=
    D.nonslot_cap x complete ht hs
  unfold appendMask
  linarith only [mul_le_mul_of_nonneg_left hc (hg x)]

theorem weighted_repr {g : Mask A → ℝ} (hg : ∀ x, 0 ≤ g x)
    {j k : J} (b d : Bool) (hk : D.ht k < D.ht j) :
    4*D.weighted g (D.value j b+D.value k d) ≤
      D.E D.bias (D.appendMask (D.appendMask g j) k) * samples J := by
  rw [weighted,← D.E_mul,← D.E_mul']
  apply D.ev_mono D.bias D.bias_range
  intro x
  have hc : 4*D.mass x (D.value j b+D.value k d) ≤
      miss (D.mark j) x * miss (D.mark k) x * samples J :=
    D.represented_cap x j k b d hk
  unfold appendMask
  linarith only [mul_le_mul_of_nonneg_left hc (hg x)]

theorem weighted_step {g : Mask A → ℝ} (hg : ∀ x, 0 ≤ g x)
    {a : A} {j : J} (ht : D.Top (D.ht j) a) :
    2*D.weighted g a ≤ D.weighted (D.appendMask g j) (a+D.value j true) +
      D.weighted (D.appendMask g j) (a+D.value j false) := by
  unfold weighted
  rw [← D.E_mul,← D.E_add]
  apply D.ev_mono D.bias D.bias_range
  intro x
  have hc : 2*D.mass x a ≤ miss (D.mark j) x *
      (D.mass x (a+D.value j true)+D.mass x (a+D.value j false)) :=
    D.recurrence x j ht
  unfold appendMask
  linarith only [mul_le_mul_of_nonneg_left hc (hg x)]

omit [Fintype J] in
theorem append_nonneg {g : Mask A → ℝ} (hg : ∀ x, 0 ≤ g x) (j : J) (x : Mask A) :
    0 ≤ D.appendMask g j x := mul_nonneg (hg x) (miss_bounds _ _).1

theorem weighted_unmarked {g : Mask A → ℝ} {a : A} {k : ℕ} (ht : D.Top k a)
    (hu : D.owner k = none) : D.weighted g a = 0 := by
  simp only [weighted,fun x => D.outside x ht hu,mul_zero,D.E_const]

theorem dispatch (complete : D.Coordinates) {g : Mask A → ℝ}
    {a : A} {k : ℕ} (ha : D.Below k a) (hn : a ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ j, D.ht j < k → D.Top (D.ht j) a → 4*D.weighted g a ≤ B) :
    4*D.weighted g a ≤ B := by
  obtain ⟨m,hm⟩ := complete _ hn
  cases hu : D.owner m with
  | none => rw [D.weighted_unmarked hm hu,mul_zero]; exact hB
  | some j =>
    obtain rfl := (D.owner_eq m j).mp hu
    exact bound j (D.lower_top hm ha) hm

theorem children (complete : D.Coordinates) {g : Mask A → ℝ}
    (hg : ∀ x, 0 ≤ g x) {a : A} {j : J} (ht : D.Top (D.ht j) a)
    (hs : D.Nonslot a) (hr : ¬D.Represented a) {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ b k, D.ht k < D.ht j → D.Top (D.ht k) (a+D.value j b) →
      D.Nonslot (a+D.value j b) → 4*D.weighted (D.appendMask g j) (a+D.value j b) ≤ B) :
    4*D.weighted g a ≤ B := by
  have he (b : Bool) : 4*D.weighted (D.appendMask g j) (a+D.value j b) ≤ B := by
    apply D.dispatch complete (D.translate j ht b) (D.translate_ne hs j b) hB
    intro k hk htop
    apply bound b k hk htop
    intro l d he
    exact hr ((D.represented_iff ht).mpr ⟨b,l,d,he⟩)
  linarith only [he true,he false,D.weighted_step hg ht]

theorem refined (complete : D.Coordinates) {g : Mask A → ℝ} (hg : ∀ x, 0 ≤ g x)
    {a : A} {j : J} (ht : D.Top (D.ht j) a) (hs : D.Nonslot a) {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ k, D.ht k < D.ht j →
      D.E D.bias (D.appendMask (D.appendMask g j) k) * samples J ≤ B) :
    4*D.weighted g a ≤ B := by
  by_cases hr : D.Represented a
  · obtain ⟨k,l,b,d,hlt,he⟩ := hr
    obtain rfl := D.inj (D.unique_top ht (D.repr_top b d hlt he))
    rw [he]
    exact (D.weighted_repr hg b d hlt).trans (bound l hlt)
  · apply D.children complete hg ht hs hr hB
    intro b k hk htop hns
    exact (D.weighted_bound (D.append_nonneg hg j) htop hns complete).trans (bound k hk)

def special (j i : J) : Prop :=
  ∃ s k l b d, D.ht k < D.ht i ∧ D.ht l < D.ht k ∧
    D.mark j+D.value i s = D.value k b+D.value l d ∧ D.mark i = D.mark k+D.mark l

theorem four_raw (hh : D.Distinct) (complete : D.Coordinates) (j i : J)
    (ht : D.Top (D.ht i) (D.mark j)) (hr : ¬D.Represented (D.mark j))
    (hno : ¬D.special j i) : 4*D.loss D.bias (D.mark j) ≤ four := by
  rw [loss,← mul_div_assoc]
  apply (div_le_iff₀ samples_pos).mpr
  have hB : 0 ≤ four * samples J :=
    mul_nonneg (by norm_num [four,eta]) samples_pos.le
  let g := miss (D.mark j)
  have hg : ∀ x, 0 ≤ g x := fun x => (miss_bounds _ x).1
  apply D.children complete hg ht (hh.sep j) hr hB
  intro s k hk htop hns
  have hc := D.append_nonneg hg i
  have quad (l : J) (hl : D.ht l < D.ht k) (hne : D.mark i ≠ D.mark k+D.mark l) :
      D.E D.bias (D.appendMask (D.appendMask (D.appendMask g i) k) l) * samples J ≤
      four * samples J :=
    mul_le_mul_of_nonneg_right (D.quad_bound hh complete j i k l ht hk hl hne) samples_pos.le
  by_cases hrep : D.Represented (D.mark j+D.value i s)
  · obtain ⟨n,l,b,d,hl,he⟩ := hrep
    obtain rfl := D.inj (D.unique_top htop (D.repr_top b d hl he))
    rw [he]
    exact (D.weighted_repr hc b d hl).trans (quad l hl (fun eq =>
      hno ⟨s,_,l,b,d,hk,hl,he,eq⟩))
  · apply D.children complete hc htop hns hrep hB
    intro b l hl htop' hs'
    have h₁ := D.append_nonneg hc k
    by_cases he : D.mark i = D.mark k+D.mark l
    · apply D.refined complete h₁ htop' hs' hB
      intro t htl
      have hne : D.mark i ≠ D.mark k + D.mark t := by
        intro bad
        have e := hh.inj (add_left_cancel (he.symm.trans bad))
        exact htl.ne (congrArg D.ht e.symm)
      apply le_trans _ (quad t (htl.trans hl) hne)
      apply mul_le_mul_of_nonneg_right _ samples_pos.le
      apply D.ev_mono D.bias D.bias_range
      intro x
      apply mul_le_mul_of_nonneg_right _ (miss_bounds _ _).1
      exact mul_le_of_le_one_right (h₁ x) (miss_bounds _ _).2
    · exact (D.weighted_bound h₁ htop' hs' complete).trans (quad l hl he)

theorem four_budget (hh : D.Distinct) (complete : D.Coordinates) (j i : J)
    (ht : D.Top (D.ht i) (D.mark j)) (hr : ¬D.Represented (D.mark j))
    (hno : ¬D.special j i) : D.Valid j b₀ D₀ := by
  obtain ⟨h₁,h₂⟩ := D.mark_bounds hh complete j
  rw [capL,ite_eq_right hr] at h₂
  have h := D.four_raw hh complete j i ht hr hno
  refine ⟨D.debit_lower hh complete j,?_⟩
  rw [pairDebit,bias,ite_eq_right hr]
  unfold debit
  norm_num [four,u,highS,sig,lowQ,b₀,D₀,q,eta] at h₁ h₂ h ⊢
  constructor <;> linarith only [h₁,h₂,h]

theorem special_loss (j i k l : J) (s b d : Bool) (_hk : D.ht k < D.ht i)
    (hl : D.ht l < D.ht k) (ht : D.Top (D.ht i) (D.mark j))
    (ha : D.mark j+D.value i s = D.value k b+D.value l d)
    (hb : D.mark j+D.value i (!s) = D.value k (!b)+D.value l (!d)) :
    4 * D.loss D.bias (D.mark j) ≤ D.E D.bias
      (fun x => miss (D.mark j) x*miss (D.mark i) x*miss (D.mark k) x) := by
  have h (x : Mask A) : 4*D.mass x (D.mark j) ≤
      miss (D.mark i) x * miss (D.mark k) x * samples J := by
    have ht' : 2*D.mass x (D.mark j) ≤ miss (D.mark i) x *
        (D.mass x (D.mark j+D.value i s) + D.mass x (D.mark j+D.value i (!s))) := by
      cases s
      · rw [Bool.not_false,add_comm (D.mass x (D.mark j+D.value i false))]
        exact D.recurrence x i ht
      · exact D.recurrence x i ht
    have h₁ : 4*D.mass x (D.mark j+D.value i s) ≤
        miss (D.mark k) x * miss (D.mark l) x * samples J := by
      rw [ha]; exact D.represented_cap x k l b d hl
    have h₂ : 4*D.mass x (D.mark j+D.value i (!s)) ≤
        miss (D.mark k) x * miss (D.mark l) x * samples J := by
      rw [hb]; exact D.represented_cap x k l (!b) (!d) hl
    have hc : miss (D.mark k) x * miss (D.mark l) x * samples J ≤
        miss (D.mark k) x * samples J :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (miss_bounds _ _).1
        (miss_bounds _ _).2) samples_pos.le
    linarith only [ht',mul_le_mul_of_nonneg_left (h₁.trans hc) (miss_bounds (D.mark i) x).1,
      mul_le_mul_of_nonneg_left (h₂.trans hc) (miss_bounds (D.mark i) x).1]
  rw [loss,← mul_div_assoc]
  apply (div_le_iff₀ samples_pos).mpr
  rw [← D.E_mul,← D.E_mul']
  apply D.ev_mono D.bias D.bias_range
  intro x
  linarith only [mul_le_mul_of_nonneg_left (h x) (miss_bounds (D.mark j) x).1]

omit [Fintype J] in
theorem shifted_mark (i : J) {a : A} (ht : D.Top (D.ht i) a) :
    D.c (a+D.mark i) = D.c a := by
  have ht' := D.add_lower_top ht (D.mark_lower i)
  unfold c
  rw [D.coeff_step D.bias i ht',D.coeff_step D.bias i ht,
    add_assoc,add_comm (D.mark i),D.mark_partner,add_assoc a (D.mark i),
    add_comm (D.mark i),D.mark_partner,Bool.not_true,Bool.not_false,add_comm (D.coeff _ _)]

omit [Fintype J] in
theorem special_character (j i k l : J) (s b d : Bool) (hk : D.ht k < D.ht i)
    (hl : D.ht l < D.ht k) (ht : D.Top (D.ht i) (D.mark j))
    (ha : D.mark j+D.value i s = D.value k b+D.value l d)
    (hb : D.mark j+D.value i (!s) = D.value k (!b)+D.value l (!d)) :
    D.c (D.mark j+D.mark k) = D.c (D.mark j) ∧
    D.c (D.mark j) = D.bias i*D.bias k/4 *
      (-(D.bias l)*(1+D.c (D.mark l)) +
       D.c (D.mark k+D.value l d) + D.c (D.mark k+D.value l (!d))) := by
  have hlower : D.Below (D.ht i) (D.mark k) :=
    fun m h => D.mark_lower k m (hk.le.trans h)
  have ht' := D.add_lower_top ht hlower
  have h₁ : D.Top (D.ht k) (D.mark j+D.value i s) := D.repr_top b d hl ha
  have h₂ : D.Top (D.ht k) (D.mark j+D.value i (!s)) := D.repr_top (!b) (!d) hl hb
  constructor
  · have r₁ := D.shifted_mark k h₁
    have r₂ := D.shifted_mark k h₂
    unfold c at *
    rw [D.coeff_step' D.bias i ht' s,D.coeff_step' D.bias i ht s,
      add_right_comm (D.mark j) (D.mark k),r₁,add_right_comm (D.mark j) (D.mark k),r₂]
  · have hlo (e : Bool) : D.Below (D.ht k) (D.value l e) :=
      fun m h => (D.top l e).1 m (hl.trans_le h)
    have h : D.c (D.mark j) =
        -(D.bias i)/2 * (D.c (D.mark j+D.value i s)+D.c (D.mark j+D.value i (!s))) :=
      D.coeff_step' D.bias i ht s
    have he : D.c (D.value l d) = -(D.bias l)/2*(1+D.c (D.mark l)) :=
      D.coeff_slot D.bias l d
    rw [h,ha,hb,D.c_slot_plus k b (hlo d),D.c_slot_plus k (!b) (hlo (!d)),
      ← D.c_slot_swap l d,he,add_comm (D.value l d) (D.mark k),
      add_comm (D.value l (!d)) (D.mark k)]
    ring

theorem special_budget (hh : D.Distinct) (complete : D.Coordinates) (j i : J)
    (ht : D.Top (D.ht i) (D.mark j)) (hr : ¬D.Represented (D.mark j))
    (h : D.special j i) : D.Valid j b₀ D₀ := by
  obtain ⟨s,k,l,b,d,hk,hl,ha,he⟩ := h
  have hb : D.mark j+D.value i (!s) = D.value k (!b)+D.value l (!d) := by
    rw [← D.mark_partner i s,← add_assoc,ha,he,add_add_add_comm,
      D.mark_partner,D.mark_partner]
  obtain ⟨e₁,e₂⟩ := D.special_character j i k l s b d hk hl ht ha hb
  have ht' := D.add_lower_top ht (b := D.mark k) (fun m h => D.mark_lower k m (hk.le.trans h))
  have hL := D.special_loss j i k l s b d hk hl ht ha hb
  have hm := D.miss_product (D.mark j) (D.mark i) (D.mark k)
  rw [D.shifted_mark i ht',D.shifted_mark i ht,e₁,
    show D.mark i + D.mark k = D.mark l by rw [he,add_right_comm,double_zero,zero_add]] at hm
  have hA : D.debit j ≤ (1+D.c (D.mark i)+D.c (D.mark k)+D.c (D.mark l))/4 := by
    unfold debit
    linarith only [hL,hm]
  have hi := D.mark_upper hh complete i
  have hu := D.mark_upper hh complete k
  have hv := D.mark_upper hh complete l
  have hw := (D.mark_bounds hh complete l).1
  have h₁ := (D.weak (D.mark_value_bounds hh complete k l d)).2
  have h₂ := (D.weak (D.mark_value_bounds hh complete k l (!d))).2
  refine ⟨D.debit_lower hh complete j,?_,?_⟩
  · unfold b₀
    linarith only [hA,hi,hu,hv]
  · rw [pairDebit,bias,ite_eq_right hr]
    norm_num [D₀,b₀,q,u,eta,sig,highS] at hi hu hv hw h₁ h₂ ⊢
    rcases D.bias_cases i with zi|zi <;> rcases D.bias_cases k with zk|zk <;>
      rcases D.bias_cases l with zl|zl <;> rw [zi,zk,zl] at e₂ <;>
      norm_num [q,sig] at e₂ <;> linarith only [e₂,hi,hu,hv,hw,h₁,h₂,hA]

/-- Both local budgets of the third comparison for every mark. -/
theorem all_certified (hh : D.Distinct) (complete : D.Coordinates) (j : J) :
    D.Certified j (D.markCap j) (D.jointCap j) := by
  by_cases hr : D.Represented (D.mark j)
  · exact D.represented hh complete j hr
  have hn : ¬D.Double j := by
    rintro ⟨i,k,l,b,d,e,hk,_,he,_⟩
    exact hr ⟨i,k,b,d,hk,he⟩
  simp only [markCap,jointCap,hr,hn,↓reduceIte]
  apply D.certified hh complete
  obtain ⟨k,ht⟩ := complete _ (hh.nz j)
  cases h : D.owner k with
  | none => exact D.mark_unmarked hh complete j ht h
  | some i =>
    obtain rfl := (D.owner_eq k i).mp h
    by_cases hs : D.special j i
    · exact D.special_budget hh complete j i ht hr hs
    · exact D.four_budget hh complete j i ht hr hs


/-! ## Signed aggregate score

Separate the two slot weights of each owner from the nonslot weights.
The term subtracted in thirdPrice is charged to the first comparison
by the transfer of Section 13.
-/

def thirdPrice (j : J) (w r t : ℝ) :=
  let s := max r 0 + max t 0
  let b := D.markCap j
  w*(7/12-b/12)+s*(1/2+(D.bias j+b-D.jointCap j)/24) +
    (min r 0 + min t 0)*(7/12) - (s-2*w)*D.delta j b w s/24

theorem local_price (hh : D.Distinct) (complete : D.Coordinates) (j : J) (w r t : ℝ) :
    D.thirdPrice j w r t ≤ w*D.averagePrice D.bias (D.mark j) +
      r*D.averagePrice D.bias (D.value j true) + t*D.averagePrice D.bias (D.value j false) := by
  have h := D.certificate_transfer hh complete (D.all_certified hh complete j)
    w (max r 0) (max t 0) (le_max_right _ _) (le_max_right _ _)
  have hr := mul_le_mul_of_nonpos_left (D.slot_upper D.bias D.bias_range j true)
    (min_le_right r 0)
  have ht := mul_le_mul_of_nonpos_left (D.slot_upper D.bias D.bias_range j false)
    (min_le_right t 0)
  have h₁ := congrArg (fun a => a*D.averagePrice D.bias (D.value j true))
    (max_add_min r 0)
  have h₂ := congrArg (fun a => a*D.averagePrice D.bias (D.value j false))
    (max_add_min t 0)
  unfold thirdPrice
  linarith only [h,hr,ht,h₁,h₂]

/-- The third comparison, including the transfer debit, for the complete
signed objective. No comparison score or collapse bound is hypothesized. -/
theorem third_comparison {V E : Type} [Fintype V] [Fintype E] [Fintype I]
    {G : MGraph V E} {edge : E ↪ I} (hg : Cographic G edge D.raw)
    (hh : D.Distinct) (complete : D.Coordinates)
    (u : I → ℝ) (r t w : J → ℝ)
    (hu : ∀ i, u i ≠ 0 → ∃ k < D.n, D.Top k (D.raw i) ∧ D.owner k = none) :
    ∃ y : Mask A, (∑ i, u i*(7/12)) + (∑ j, D.thirdPrice j (w j) (r j) (t j)) ≤
      (∑ i, u i * bit (y (D.raw i))) +
      (∑ j, (w j * bit (y (D.mark j)) + r j * bit (y (D.value j true)) +
        t j * bit (y (D.value j false)))) := by
  let weight := Sum.elim (fun i => u i + collect D.p r i + collect D.v t i) w
  obtain ⟨y,hy⟩ := D.biased_score D.bias hg D.bias_range weight
  have eq (f : A → ℝ) :
      (∑ i, weight i * f (augmented D.raw D.p D.v i)) =
      (∑ i, u i * f (D.raw i)) +
      (∑ j, (w j * f (D.mark j) + r j * f (D.value j true) +
        t j * f (D.value j false))) := by
    simp only [weight,Fintype.sum_sum_type,augmented,Sum.elim_inl,Sum.elim_inr,add_mul,
      sum_add_distrib,collect_sum]
    simp only [mark,value,slot,↓reduceIte,Bool.false_eq_true]
    ring
  have h₁ : (∑ i, u i*(7/12)) = ∑ i, u i*D.averagePrice D.bias (D.raw i) := by
    apply sum_congr rfl
    intro i _
    by_cases hz : u i = 0
    · simp [hz]
    · obtain ⟨k,hk,ht,ho⟩ := hu i hz
      rw [D.ordinary_unmarked ht hk ho]
  unfold score at hy
  rw [eq,eq (fun a => bit (y a))] at hy
  rw [h₁]
  exact ⟨y,le_trans (add_le_add le_rfl (sum_le_sum fun j _ =>
    D.local_price hh complete j (w j) (r j) (t j))) hy⟩

end System
end Reservations.Selection
