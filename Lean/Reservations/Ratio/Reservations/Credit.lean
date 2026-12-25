import Reservations.Cubic

/-! ## The extra witness credit for a single representation

The same conditional estimate works for the actual loss. Each of the two
specified bits has conditional probability between (1-q)/2 and (1+q)/2.
Even the ratio of the squares of these bounds exceeds 1/10.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity
set_option maxHeartbeats 1000000
variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

def α : ℝ := (1-q)/2
def β : ℝ := (1+q)/2

theorem prob_tight (k : ℕ) (x : Mask A) : α ≤ D.prob D.bias k x ∧ D.prob D.bias k x ≤ β := by
  unfold prob
  cases D.owner k with
  | none => norm_num [α,β,q]
  | some j =>
    dsimp only
    unfold miss ind char
    rcases D.bias_cases j with h|h <;> rw [h] <;>
      split <;> split <;> norm_num [q,sig,α,β]

theorem tight (k : ℕ) {a : A} (ha : D.Top k a) (hk : k < D.n)
    {f : Mask A → ℝ} (hf : D.Earlier k f) (hn : ∀ x, 0 ≤ f x) :
    α*D.E D.bias f ≤ D.E D.bias (fun x => miss a x*f x) ∧
      D.E D.bias (fun x => miss a x*f x) ≤ β*D.E D.bias f := by
  have h' : D.Earlier (k+1) (fun x => miss a x * f x) := by
    intro l hl x
    dsimp only
    rw [D.earlier_miss ha.1 l hl,hf l (by omega)]
  have ht (x : Mask A) :
      α * f x ≤ D.change D.bias k (fun y => miss a y*f y) x ∧
      D.change D.bias k (fun y => miss a y*f y) x ≤ β * f x := by
    have hm : miss a (x+D.test k) = 1-miss a x := by
      rw [miss_char,miss_char,D.toggled ha]; ring
    rw [change,hm,hf k le_rfl]
    obtain ⟨h₁,h₂⟩ := D.prob_tight k x
    have hsum : α+β=1 := by unfold α β; ring
    have h₃ : α ≤ 1-D.prob D.bias k x := by linarith
    have h₄ : 1-D.prob D.bias k x ≤ β := by linarith
    by_cases e : x a = 0
    · rw [show miss a x = 1 from ite_eq_left e]
      constructor <;> linarith only [mul_le_mul_of_nonneg_right h₃ (hn x),
        mul_le_mul_of_nonneg_right h₄ (hn x)]
    · rw [show miss a x = 0 from ite_eq_right e]
      constructor <;> linarith only [mul_le_mul_of_nonneg_right h₁ (hn x),
        mul_le_mul_of_nonneg_right h₂ (hn x)]
  unfold E
  rw [D.earlier_ev D.bias h' hk,D.earlier_ev D.bias hf hk.le,ev]
  have lin (t : ℝ) : D.ev D.bias k (fun x => t*f x) = t*D.ev D.bias k f := by
    simpa only [zero_mul,add_zero] using D.ev_linear D.bias k t 0 f f
  rw [← lin α,← lin β]
  exact ⟨D.ev_mono D.bias D.bias_range k (fun x => (ht x).1),
    D.ev_mono D.bias D.bias_range k (fun x => (ht x).2)⟩

theorem more_credit {k m : ℕ} {a h : A} (ha : D.Top k a) (hh : D.Top m h)
    (hm : m < k) (hk : k < D.n)
    {f : Mask A → ℝ} (hf : D.Earlier m f) (hn : ∀ x, 0 ≤ f x) :
    11/10 * D.E D.bias (fun x => miss a x * (miss h x * f x)) ≤
      D.E D.bias (fun x => miss a x * f x) := by
  have h₀ : 0 ≤ D.E D.bias f := by
    rw [← D.E_const D.bias 0]
    exact D.ev_mono D.bias D.bias_range D.n hn
  have h₁ := (D.tight m hh (hm.trans hk) hf hn).2
  have h₂ := (D.tight k ha hk (f := fun x => miss h x * f x)
    (fun l hl x => by dsimp only; rw [D.earlier_miss hh.1 l (by omega),hf l (by omega)])
    (fun x => mul_nonneg (miss_bounds h x).1 (hn x))).2
  have h₃ := (D.tight k ha hk (f := fun x => f x - miss h x * f x)
    (fun l hl x => by dsimp only; rw [D.earlier_miss hh.1 l (by omega),hf l (by omega)])
    (fun x => sub_nonneg.mpr (mul_le_of_le_one_left (hn x) (miss_bounds h x).2))).1
  simp only [mul_sub,D.E_sub] at h₃
  norm_num [α,β,q] at h₁ h₂ h₃
  linarith only [h₀,h₁,h₂,h₃]

variable [Fintype J]

theorem slot_earlier (l : J) (d : Bool) :
    D.Earlier (D.ht l) (fun x => D.mass x (D.value l d)) := by
  intro k hk x
  have he : D.count (x+D.test k) l = D.count x l := by
    simp only [count,Allowed,D.earlier_run l k hk,LinearMap.add_apply,
      D.mark_lower l k hk,add_zero]
  exact mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
    ((D.slot_mass _ l d).trans (he.trans (D.slot_mass _ l d).symm))

omit [Fintype J] in
/-- Every designation selecting the lower witness at l forces an exception
at j. This is independent of whether the intervening mark at i is hit. -/
theorem witness_excludes (x : Mask A) (s : J → Bool)
    (j i l : J) (b d : Bool) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b+D.value l d) (hy : D.Falls x s (D.value l d)) :
    ¬D.Clear j (D.run x s (D.ht j)) := by
  have htop := D.repr_top b d hlt ha
  have hj := D.lower_top htop (D.mark_lower j)
  have hb : D.Below (D.ht j) (D.value l d) := fun k h => (D.top l d).1 k (by omega)
  have hw := (D.stable x s hb (D.bound j).le).mp hy
  intro hc
  apply hc.2 (D.slot i b)
  change D.mark j + D.value i b ∈ D.L x s (D.ht j)
  rw [ha,add_right_comm,double_zero,zero_add]
  exact hw

theorem paired_accept (x : Mask A)
    (j i l : J) (b d : Bool) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b+D.value l d) :
    D.accepted x j + D.mass x (D.value l d) ≤ samples J := by
  unfold accepted mass
  rw [← sum_add_distrib]
  have h (s : J → Bool) :
      ind (D.Clear j (D.run x s (D.ht j))) + ind (D.Falls x s (D.value l d)) ≤ 1 := by
    by_cases hy : D.Falls x s (D.value l d)
    · simp [ind,hy,D.witness_excludes x s j i l b d hlt ha hy]
    · simpa [ind,hy] using ind_le_one (D.Clear j (D.run x s (D.ht j)))
  have hb := sum_le_sum (s := univ) (fun s _ => h s)
  simpa only [sum_const,nsmul_eq_mul,card_univ,mul_one,samples] using hb

theorem credit (j i l : J) (b d : Bool) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b+D.value l d)
    {m : ℕ} (hm : D.Top m (D.mark i)) (hl : D.ht l ≤ m) :
    D.E D.bias (fun x => D.count x j) +
      (11/10)*2*D.E D.bias (fun x => miss (D.mark j) x * D.mass x (D.mark j)) ≤
      D.E D.bias (miss (D.mark j)) * samples J := by
  let y := fun x => D.mass x (D.value l d)
  have h₀ := D.more_credit (D.repr_top b d hlt ha) hm (D.lower_top hm (D.mark_lower i))
    (D.bound i) (f := y)
    (fun k hk => D.slot_earlier l d k (hl.trans hk))
    (fun _ => sum_nonneg (fun _ _ => ind_nonneg _))
  have h₁ : D.E D.bias (fun x => 2*(miss (D.mark j) x * D.mass x (D.mark j))) ≤
      D.E D.bias (fun x => miss (D.mark j) x * (miss (D.mark i) x * y x)) := by
    apply D.ev_mono D.bias D.bias_range
    intro x
    have hp : 2*D.mass x (D.mark j) ≤ miss (D.mark i) x * y x := by
      rw [ha]; exact D.mass_product x i l b d hlt
    linarith only [mul_le_mul_of_nonneg_left hp (miss_bounds (D.mark j) x).1]
  have h₂ : D.E D.bias (fun x => D.count x j + miss (D.mark j) x * y x) ≤
      D.E D.bias (fun x => miss (D.mark j) x * samples J) := by
    apply D.ev_mono D.bias D.bias_range
    intro x
    rw [D.count_eq]
    change miss (D.mark j) x * _ + _ ≤ _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (D.paired_accept x j i l b d hlt ha)
      (miss_bounds (D.mark j) x).1
  rw [D.E_mul] at h₁
  rw [D.E_add,D.E_mul'] at h₂
  linarith only [h₀,h₁,h₂]

theorem strong_slot_saving (j i l : J) (b d e : Bool) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b+D.value l d)
    {m : ℕ} (hm : D.Top m (D.mark i)) (hl : D.ht l ≤ m) :
    D.loss D.bias (D.value j e) ≤ (1-D.bias j)*(1+D.c (D.mark j))/8 -
      (1-D.bias j)*(11/10)/2 * D.loss D.bias (D.mark j) := by
  have h := D.credit j i l b d hlt ha hm hl
  rw [D.miss_mean] at h
  rw [D.slot_loss,loss,c]
  have hi := samples_pos (J := J)
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (D.bias_range j).2)]

/-- The estimates consumed in the final pricing transfer. -/
def Certified (j : J) (b d : ℝ) : Prop :=
  -D.capL j ≤ D.debit j ∧ D.debit j ≤ b ∧
    ∀ e, 1/2 + (D.bias j + D.debit j - d)/24 ≤ D.averagePrice D.bias (D.value j e)

theorem certified (hh : D.Distinct) (complete : D.Coordinates) {j : J} {b d : ℝ}
    (hv : D.Valid j b d) : D.Certified j b d := by
  refine ⟨hv.1,hv.2.1,fun e => ?_⟩
  linarith only [hv.2.2,(D.priced_pair hh complete j e).2]

theorem high_single (hh : D.Distinct) (complete : D.Coordinates)
    (j i l : J) (b d : Bool) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b+D.value l d)
    {m : ℕ} (hm : D.Top m (D.mark i)) (hl : D.ht l ≤ m)
    (hd : D.Nonslot (D.mark i+D.value l d)) : D.Certified j b₁ D₁ := by
  have hmj : D.Represented (D.mark j) := ⟨i,l,b,d,hlt,ha⟩
  have hzj : D.bias j = sig := ite_eq_left hmj
  have hu := D.mark_upper hh complete j
  have hA : D.debit j ≤ b₁ := by
    linarith only [D.triple_bound j i l b d hlt ha,D.X_high hh complete i l d hlt hm hl hd]
  refine ⟨D.debit_lower hh complete j,hA,fun e => ?_⟩
  have he := D.strong_slot_saving j i l b d e hlt ha hm hl
  rw [hzj] at he
  rw [averagePrice,D.coeff_slot,hzj,debit]
  unfold c at *
  norm_num [D₁,b₁,q,lowQ,eta,sig] at hu hA he ⊢
  unfold debit c at hA
  linarith only [hA,he,hu]

theorem single (hh : D.Distinct) (complete : D.Coordinates)
    (j i l : J) (b d : Bool) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b+D.value l d)
    (hd : D.Nonslot (D.mark i+D.value l d)) : D.Certified j b₁ D₁ := by
  obtain ⟨m,hm⟩ := complete _ (hh.nz i)
  rcases lt_or_ge m (D.ht l) with hlo|hhi
  · have hb : D.Below (D.ht l) (D.mark i) := fun k hk => hm.1 k (hlo.trans_le hk)
    exact D.certified hh complete (D.low_single hh complete j i l b d hlt ha hb)
  · exact D.high_single hh complete j i l b d hlt ha hm hhi hd

def Double (j : J) : Prop :=
  ∃ i k l b d e, D.ht k < D.ht i ∧ D.ht l < D.ht i ∧
      D.mark j = D.value i b+D.value k d ∧ D.mark j = D.value i (!b)+D.value l e

def markCap (j : J) :=
  if D.Double j then b₃ else if D.Represented (D.mark j) then b₁ else b₀
def jointCap (j : J) :=
  if D.Double j then D₃ else if D.Represented (D.mark j) then D₁ else D₀

theorem represented (hh : D.Distinct) (complete : D.Coordinates)
    (j : J) (hr : D.Represented (D.mark j)) : D.Certified j (D.markCap j) (D.jointCap j) := by
  unfold markCap jointCap
  by_cases h : D.Double j
  · rw [ite_eq_left h,ite_eq_left h]
    obtain ⟨i,k,l,b,d,e,hk,hl,h₁,h₂⟩ := h
    exact D.certified hh complete (D.double_bounds hh complete j i k l b d e hk hl h₁ h₂)
  · simp only [h,hr,↓reduceIte]
    obtain ⟨i,l,b,d,hlt,ha⟩ := hr
    apply D.single hh complete j i l b d hlt ha
    intro k e he
    have htop := D.repr_top b d hlt ha
    have hv : D.mark j + D.value i (!b) = D.value k e := by
      rw [ha,add_right_comm,D.partner,he]
    obtain ⟨eq,hk⟩ := D.repr_from htop (!b) e hv
    exact h ⟨i,l,k,b,d,e,hlt,hk,ha,eq⟩

theorem certificate_transfer (hh : D.Distinct) (complete : D.Coordinates)
    {j : J} {b d : ℝ} (hv : D.Certified j b d)
    (w r t : ℝ) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    w*(7/12-b/12)+(r+t)*(1/2+(D.bias j+b-d)/24) ≤
      w*D.averagePrice D.bias (D.mark j)+r*D.averagePrice D.bias (D.value j true) +
      t*D.averagePrice D.bias (D.value j false) + (r+t-2*w)*D.delta j b w (r+t)/24 := by
  have hm := (D.priced_pair hh complete j true).1
  have h₁ := mul_le_mul_of_nonneg_left (hv.2.2 true) hr
  have h₂ := mul_le_mul_of_nonneg_left (hv.2.2 false) ht
  rw [hm,delta]
  split
  next h =>
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hv.1 (sub_nonneg.mpr h.le)]
  next h =>
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hv.2.1 (sub_nonneg.mpr (le_of_not_gt h))]

end System
end Reservations.Selection
