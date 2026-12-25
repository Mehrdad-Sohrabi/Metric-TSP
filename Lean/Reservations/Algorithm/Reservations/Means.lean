import Reservations.Short

/-!
# Donor prices as finite expectations

The two independent randomness sources are the uniform mask and one
uniform orientation at each owner. The first-stage error may depend on
the entire history. The identity here uses no independence assumption
on that error and permits the actual signed slot coefficients.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity
set_option maxHeartbeats 1000000

variable {I J A : Type} [AddCommGroup A] [Module F A]
namespace System

variable (D : System I J A) [Fintype J]
abbrev Draw (J A : Type) [AddCommGroup A] [Module F A] := Mask A → (J → Bool) → ℝ
abbrev Plan (J A : Type) [AddCommGroup A] [Module F A] := Mask A → (J → Bool) → Panel A

def mean (f : Draw J A) := D.E 0 (fun x => (∑ s : J → Bool, f x s)/samples J)

theorem mean_add (f g : Draw J A) :
    D.mean (fun x s => f x s + g x s) = D.mean f + D.mean g := by
  simp only [mean,sum_add_distrib,add_div,D.E_add]

theorem mean_sub (f g : Draw J A) :
    D.mean (fun x s => f x s - g x s) = D.mean f - D.mean g := by
  simp only [mean,sum_sub_distrib,sub_div,D.E_sub]

theorem mean_mul (a : ℝ) (f : Draw J A) :
    D.mean (fun x s => a * f x s) = a*D.mean f := by
  simp only [mean,← mul_sum,mul_div_assoc,D.E_mul]

theorem mean_sum {K : Type} (U : Finset K) (f : K → Draw J A) :
    D.mean (fun x s => ∑ i ∈ U, f i x s) = ∑ i ∈ U, D.mean (f i) := by
  have h (x : Mask A) : (∑ s : J → Bool, ∑ i ∈ U, f i x s)/samples J =
      ∑ i ∈ U, ((∑ s : J → Bool, f i x s)/samples J) := by rw [sum_comm,sum_div]
  rw [mean,funext h]
  exact D.E_sum 0 U (fun i x => (∑ s : J → Bool, f i x s)/samples J)

theorem mean_ignore (f : Mask A → ℝ) : D.mean (fun x _ => f x) = D.E 0 f := by
  have he (x : Mask A) : (∑ _s : J → Bool, f x)/samples J = f x := by
    rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]
    exact mul_div_cancel_right₀ _ samples_pos.ne'
  rw [mean,funext he]

theorem mean_const (c : ℝ) : D.mean (fun _ _ => c) = c := by
  rw [D.mean_ignore,D.E_const]

theorem mean_max (f : Draw J A) : ∃ x s, D.mean f ≤ f x s := by
  unfold mean E
  obtain ⟨x,hx⟩ := D.ev_le_some 0 (fun _ => fair) D.n
    (fun x => (∑ s : J → Bool, f x s)/samples J)
  obtain ⟨s,_,hs⟩ := univ.exists_max_image (f x) univ_nonempty
  refine ⟨x,s,hx.trans ((div_le_iff₀ samples_pos).mpr ?_)⟩
  have he := sum_le_sum (s := univ) hs
  rw [sum_const,nsmul_eq_mul,card_univ,mul_comm] at he
  exact he

/-- Negative exactly for the active slot opposite the designation. -/
def dir (j : J) (b : Bool) (x : Mask A) (s : J → Bool) : ℝ :=
  if x (D.mark j) = 0 ∧ s j ≠ b then -1 else 1

omit [Fintype J] in
theorem dir_flip (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    D.dir j b x s + D.dir j b x (flip j s) = 2*(1-miss (D.mark j) x) := by
  by_cases h : x (D.mark j) = 0 <;> cases b <;> cases hs : s j <;>
    norm_num [dir,miss,ind,h,hs,flip]

theorem dir_mean (hh : D.Distinct) (g : D.Regular) (j : J) (b : Bool) :
    D.mean (fun x s => miss (D.value j b) x * D.dir j b x s) = 1/4 := by
  have he (x : Mask A) : (∑ s : J → Bool, miss (D.value j b) x * D.dir j b x s)/samples J =
      miss (D.value j b) x*(1-miss (D.mark j) x) := by
    have ht := (flipEquiv j).sum_comp (fun s => D.dir j b x s)
    change (∑ s, D.dir j b x (flip j s)) = _ at ht
    have hs := sum_congr (s₁ := univ) rfl (fun s _ => D.dir_flip j b x s)
    rw [sum_add_distrib,ht,sum_const,nsmul_eq_mul,card_univ] at hs
    rw [← mul_sum,div_eq_iff samples_pos.ne']
    unfold samples
    linarith only [congrArg (fun y => miss (D.value j b) x * y) hs]
  rw [mean,funext he,D.fair_draw (D.top j b) (D.bound j)
    (f := fun x => 1-miss (D.mark j) x) (fun k hk x => by
      dsimp only
      rw [D.earlier_miss (D.mark_lower j) k hk]),
    D.E_sub,D.E_const,D.miss_mean,D.fair_mark hh g.complete j]
  norm_num

structure Donors (P : Plan J A) (u : I → ℝ) : Prop where
  localTests : ∀ x s, (P x s).Local D
  active : ∀ (x : Mask A) s j b, x (D.mark j) = 0 →
    ((P x s).sign (D.value j b) = true ↔ s j = b)
  retained : ∀ (x : Mask A) s j b, x (D.mark j) ≠ 0 →
    x (D.value j b) = 0 → (P x s).sign (D.value j b) = true
  ordinary : ∀ (x : Mask A) s i, u i ≠ 0 → x (D.raw i) = 0 →
    (P x s).row (D.raw i) = if 0 ≤ u i then 7/12 else 1/2

variable {P : Plan J A} {u : I → ℝ}

omit [Fintype J] in
theorem slot_ne (j : J) (b : Bool) : D.value j b ≠ 0 := by
  intro h
  have he := (D.top j b).2
  rw [h,map_zero] at he
  exact zero_ne_one he

omit [Fintype J] in
theorem slot_row (h : D.Donors P u) (x : Mask A) (s : J → Bool) (j : J) (b : Bool) :
    maskedValue (x (D.value j b)) ((P x s).row (D.value j b)) =
      1/2 + 3/10*(miss (D.value j b) x*D.dir j b x s) -
      1/5*(miss (D.value j b) x*D.dir j b x s*(P x s).err (D.value j b)) := by
  by_cases hn : x (D.value j b) = 0
  · by_cases h₁ : x (D.mark j) = 0
    · have hs := h.active x s j b h₁
      unfold maskedValue miss ind dir Panel.row
      by_cases h₂ : s j = b <;> simp [hn,h₁,hs,h₂,D.slot_ne j b] <;> ring
    · have hs := h.retained x s j b h₁ hn
      simp only [maskedValue,miss,ind,dir,Panel.row,hn,h₁,hs,D.slot_ne j b,↓reduceIte,false_and]
      ring
  · simp [maskedValue,miss,ind,hn]

omit [Fintype J] in
theorem mark_row (h : D.Donors P u) (x : Mask A) (s : J → Bool) (j : J) :
    maskedValue (x (D.mark j)) |(P x s).row (D.value j true)-(P x s).row (D.value j false)| =
      1/2 + 1/10*miss (D.mark j) x - 1/5*(miss (D.mark j) x*(P x s).pairSum D j) := by
  by_cases hm : x (D.mark j) = 0
  · have h₁ := h.active x s j true hm
    have h₂ := h.active x s j false hm
    have he := (h.localTests x s).small (D.value j true)
    have hf := (h.localTests x s).small (D.value j false)
    cases hs : s j <;>
      simp [maskedValue,miss,ind,hm,Panel.row,D.slot_ne,h₁,h₂,hs,Panel.pairSum]
    · rw [abs_of_nonpos (by linarith [he.2,hf.2])]
      ring
    · rw [abs_of_nonneg (by linarith [he.2,hf.2])]
      ring
  · simp [maskedValue,miss,ind,hm]

def ownMean (P : Plan J A) (j : J) :=
  2 * D.mean (fun x s => miss (D.mark j) x*(P x s).pairSum D j)

def slotMean (P : Plan J A) (j : J) (b : Bool) :=
  D.mean (fun x s => miss (D.value j b) x * D.dir j b x s * (P x s).err (D.value j b))

theorem slot_mean (h : D.Donors P u) (hh : D.Distinct) (g : D.Regular) (j : J) (b : Bool) :
    D.mean (fun x s => maskedValue (x (D.value j b)) ((P x s).row (D.value j b))) =
      23/40 - D.slotMean P j b/5 := by
  simp only [D.slot_row h,D.mean_sub,D.mean_add,D.mean_const,D.mean_mul,D.dir_mean hh g]
  unfold slotMean
  ring

theorem mark_mean (h : D.Donors P u) (hh : D.Distinct) (g : D.Regular) (j : J) :
    D.mean (fun x s => maskedValue (x (D.mark j))
      |(P x s).row (D.value j true)-(P x s).row (D.value j false)|) =
      11/20-D.ownMean P j/10 := by
  simp only [D.mark_row h,D.mean_sub,D.mean_add,D.mean_const,D.mean_mul]
  rw [D.mean_ignore,D.miss_mean,D.fair_mark hh g.complete,ownMean]
  ring

def ordinaryPrice (v : ℝ) : ℝ := if 0 ≤ v then 13/24 else 1/2

theorem ordinary_mean (h : D.Donors P u) (hu : D.UnmarkedSupport u) (i : I) :
    D.mean (fun x s => u i*maskedValue (x (D.raw i)) ((P x s).row (D.raw i))) =
      u i*ordinaryPrice (u i) := by
  by_cases hz : u i = 0
  · simp only [hz,zero_mul,D.mean_const]
  obtain ⟨k,hk,ht,_⟩ := hu i hz
  have he (x : Mask A) (s : J → Bool) :
      u i*maskedValue (x (D.raw i)) ((P x s).row (D.raw i)) =
        u i*(1/2 + (if 0 ≤ u i then 1/12 else 0)*miss (D.raw i) x) := by
    by_cases e : x (D.raw i) = 0
    · rw [h.ordinary x s i hz e]
      by_cases he : 0 ≤ u i <;> norm_num [maskedValue,e,he,miss,ind,hz]
    · simp [maskedValue,e,miss,ind]
  simp only [he,D.mean_ignore,D.E_mul,D.E_add,D.E_const,D.miss_mean,D.fair_coeff ht hk]
  unfold ordinaryPrice
  split_ifs <;> ring

def donorPrice (P : Plan J A) (j : J) (w r t : ℝ) :=
  w*(11/20-D.ownMean P j/10) + r*(23/40-D.slotMean P j true/5) +
    t*(23/40-D.slotMean P j false/5)

def requiredPrice (j : J) (w r t : ℝ) :=
  (1+T+V)*Cover.pHat*(w+r+t) -
    T*(w*(7/12-D.collapse j/3)+(r+t)*(1/2+(2*D.collapse j+D.gain j)/12)) -
    V*D.thirdPrice j w r t

variable [Fintype I]

theorem first_split (r t w : J → ℝ) (x : Mask A) (s : J → Bool) (P : Plan J A) :
    D.firstValue u r t w x ((P x s).row ∘ D.raw) =
    (∑ i, u i*maskedValue (x (D.raw i)) ((P x s).row (D.raw i))) +
    (∑ j, (w j*maskedValue (x (D.mark j))
        |(P x s).row (D.value j true)-(P x s).row (D.value j false)| +
      r j*maskedValue (x (D.value j true)) ((P x s).row (D.value j true)) +
      t j*maskedValue (x (D.value j false)) ((P x s).row (D.value j false)))) := by
  simp only [firstValue,ordinary,Function.comp_apply,add_mul,sum_add_distrib,collect_sum]
  simp only [value,slot,↓reduceIte,Bool.false_eq_true]
  ring

theorem donor_means (h : D.Donors P u) (hh : D.Distinct) (g : D.Regular)
    (hu : D.UnmarkedSupport u) (r t w : J → ℝ) :
    D.mean (fun x s => D.firstValue u r t w x ((P x s).row ∘ D.raw)) =
      (∑ i, u i * ordinaryPrice (u i)) + ∑ j, D.donorPrice P j (w j) (r j) (t j) := by
  simp only [D.first_split,D.mean_add]
  rw [D.mean_sum univ (fun i x s => u i*maskedValue (x (D.raw i)) ((P x s).row (D.raw i))),
    D.mean_sum univ (fun j x s => w j*maskedValue (x (D.mark j))
        |(P x s).row (D.value j true)-(P x s).row (D.value j false)| +
      r j*maskedValue (x (D.value j true)) ((P x s).row (D.value j true)) +
      t j*maskedValue (x (D.value j false)) ((P x s).row (D.value j false)))]
  simp only [D.ordinary_mean h hu,D.mean_add,D.mean_mul,D.mark_mean h hh g,
    D.slot_mean h hh g,donorPrice]

theorem ordinary_budget (a : ℝ) :
    (1+T+V)*Cover.pHat*a-T*(a*(7/12))-V*(a*(7/12)) ≤ a * ordinaryPrice a := by
  unfold T V Cover.pHat ordinaryPrice
  split <;> linarith

theorem vector_of_donors (h : D.Donors P u) (hh : D.Distinct) (g : D.Regular)
    (hu : D.UnmarkedSupport u) (r t w : J → ℝ)
    (fund : ∀ j, D.requiredPrice j (w j) (r j) (t j) ≤ D.donorPrice P j (w j) (r j) (t j)) :
    D.PriceVector u r t w := by
  obtain ⟨x,s,hx⟩ := D.mean_max (fun x s => D.firstValue u r t w x ((P x s).row ∘ D.raw))
  rw [D.donor_means h hh g hu] at hx
  refine ⟨x,(P x s).row ∘ D.raw,(P x s).constraints D (h.localTests x s) g hh,?_⟩
  have h₁ := sum_le_sum (s := univ) (fun i _ => ordinary_budget (u i))
  have h₂ := sum_le_sum (s := univ) (fun j _ => fund j)
  simp only [requiredPrice,sum_sub_distrib,← mul_sum] at h₁ h₂
  unfold required evaluation uniformValue third
  simp only [mul_one]
  linarith only [hx,h₁,h₂]

def DonorTarget : Prop := ∀ (u : I → ℝ) (r t w : J → ℝ),
  D.UnmarkedSupport u → (∀ j, 0 ≤ w j) →
  ∃ P : Plan J A, D.Donors P u ∧
    ∀ j, D.requiredPrice j (w j) (r j) (t j) ≤ D.donorPrice P j (w j) (r j) (t j)

theorem first_of_donors (hh : D.Distinct) (g : D.Regular)
    (h : D.DonorTarget) : D.FirstTarget := by
  intro u r t w hu hw
  obtain ⟨P,hP,hfund⟩ := h u r t w hu hw
  exact D.vector_of_donors hP hh g hu r t w hfund

end System
end Reservations.Selection
