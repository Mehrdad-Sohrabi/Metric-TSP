import Reservations.Payments

/-!
# Saturating the available slot credits

Work directly with the measured uniform-mask gain and mark collapse.
An optional payment on a negatively oriented C slot is interpolated
separately for each orientation. This gives explicit numerical tests for
the preliminary charges that suffice for the signed projection.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity
set_option maxHeartbeats 1300000
variable {I J A : Type} [AddCommGroup A] [Module F A]
namespace System

variable (D : System I J A) {f f' : Payments J A} {u : I → ℝ} {w : J → Bool → ℝ}

def Pointwise (f f' : Payments J A) : Prop := ∀ j b x s, f j b x s ≤ f' j b x s

theorem tariff_mono (hl : Pointwise f f') (x : Mask A) (s : J → Bool) (a : A) :
    D.tariff u w f x s a ≤ D.tariff u w f' x s a := by
  unfold tariff byRow
  split
  · dsimp only
    split
    · exact hl _ _ _ _
    · exact le_rfl
  · exact le_rfl

theorem more_funds (hf : D.Funded u w f) (hl : Pointwise f f') (hr : Bounded f') :
    D.Funded u w f' := by
  have hm := D.tariff_mono (u := u) (w := w) hl
  refine ⟨hr,?_,?_⟩
  · intro x s j a b hj ha hb he hx hn hn' hs
    exact (hf.four x s j a b hj ha hb he hx hn hn' hs).trans
      (add_le_add (add_le_add (add_le_add (hl _ _ _ _) (hl _ _ _ _)) (hm _ _ _)) (hm _ _ _))
  · intro x s j a b c hj h₁ h₂ h₃ he ha hb hc hs
    exact (hf.five x s j a b c hj h₁ h₂ h₃ he ha hb hc hs).trans
      (add_le_add (add_le_add (add_le_add (add_le_add (hl _ _ _ _) (hl _ _ _ _))
        (hm _ _ _)) (hm _ _ _)) (hm _ _ _))

def Cneg (j : J) (b : Bool) (x : Mask A) (s : J → Bool) : Prop :=
  x (D.mark j) = 0 ∧ x (D.value j b) = 0 ∧ s j ≠ b

def addPayment (f : Payments J A) (t : J → Bool → ℝ) (j : J) (b : Bool)
    (x : Mask A) (s : J → Bool) : ℝ :=
  if D.Cneg j b x s then f j b x s + t j b * (2-f j b x s) else f j b x s

theorem addPayment_ok (hf : Bounded f) {t : J → Bool → ℝ}
    (ht : ∀ j b, 0 ≤ t j b ∧ t j b ≤ 1) :
    Pointwise f (D.addPayment f t) ∧ Bounded (D.addPayment f t) := by
  have h (j : J) (b : Bool) (x : Mask A) (s : J → Bool) :
      f j b x s ≤ D.addPayment f t j b x s ∧ D.addPayment f t j b x s ≤ 2 := by
    unfold addPayment
    split
    · have hi := sub_nonneg.mpr (hf j b x s).2
      exact ⟨le_add_of_nonneg_right (mul_nonneg (ht j b).1 hi),by
        linarith only [mul_le_of_le_one_left hi (ht j b).2]⟩
    · exact ⟨le_rfl,(hf j b x s).2⟩
  exact ⟨fun j b x s => (h j b x s).1,fun j b x s =>
    ⟨(hf j b x s).1.trans (h j b x s).1,(h j b x s).2⟩⟩

variable [Fintype J]

def room (f : Payments J A) (j : J) (b : Bool) :=
  8*D.mean (fun x s => ind (D.Cneg j b x s)*(2-f j b x s))

theorem credit_update (f : Payments J A) (t : J → Bool → ℝ) (j : J) (b : Bool) :
    D.creditC (D.addPayment f t) j b = D.creditC f j b + t j b * D.room f j b := by
  have eq (x : Mask A) (s : J → Bool) :
      miss (D.value j b) x * miss (D.mark j) x * D.dir j b x s * D.addPayment f t j b x s =
      miss (D.value j b) x * miss (D.mark j) x * D.dir j b x s * f j b x s -
      t j b * (ind (D.Cneg j b x s)*(2-f j b x s)) := by
    by_cases h : D.Cneg j b x s
    · obtain ⟨hm,hv,hb⟩ := h
      simp [addPayment,Cneg,miss,dir,ind,hm,hv,hb]
      ring
    · simp only [addPayment,ind,h,↓reduceIte,zero_mul,mul_zero,sub_zero]
  simp only [creditC,room,eq,D.mean_sub,D.mean_mul]
  ring

theorem charge_update (f : Payments J A) (t : J → Bool → ℝ) (j : J) :
    D.activeCost (D.addPayment f t) j = D.activeCost f j +
      (t j true * D.room f j true+t j false * D.room f j false)/4 := by
  have eq (x : Mask A) (s : J → Bool) :
      miss (D.mark j) x * (D.addPayment f t j true x s+D.addPayment f t j false x s) =
      miss (D.mark j) x * (f j true x s+f j false x s) +
      (t j true * (ind (D.Cneg j true x s)*(2-f j true x s)) +
        t j false * (ind (D.Cneg j false x s)*(2-f j false x s))) := by
    have helper (b : Bool) : miss (D.mark j) x * D.addPayment f t j b x s =
        miss (D.mark j) x * f j b x s + t j b * (ind (D.Cneg j b x s)*(2-f j b x s)) := by
      by_cases h : D.Cneg j b x s
      · simp [addPayment,miss,ind,h,h.1]
      · simp [addPayment,ind,h]
    rw [mul_add,helper,helper]
    ring
  simp only [activeCost,room,eq,D.mean_add,D.mean_mul]
  ring

def levelUp (f : Payments J A) (C : J → ℝ) (j : J) (b : Bool) :=
  (C j-D.creditC f j b)/D.room f j b

def topup (f : Payments J A) (C : J → ℝ) := D.addPayment f (D.levelUp f C)

def baseCost (f : Payments J A) (j : J) :=
  2*D.activeCost f j - (D.creditC f j true + D.creditC f j false)/2

def Fits (f : Payments J A) (C : J → ℝ) : Prop :=
  ∀ j b, D.creditC f j b ≤ C j ∧ C j ≤ D.creditC f j b+D.room f j b

theorem level_bounds {C : J → ℝ} (h : D.Fits f C) (j : J) (b : Bool) :
    (0 ≤ D.levelUp f C j b ∧ D.levelUp f C j b ≤ 1) ∧
    D.levelUp f C j b * D.room f j b = C j-D.creditC f j b := by
  obtain ⟨hl,hu⟩ := h j b
  unfold levelUp
  by_cases hr : D.room f j b = 0
  · rw [hr,div_zero,zero_mul]
    exact ⟨⟨le_rfl,by norm_num⟩,by linarith only [hl,hu,hr]⟩
  have ht : 0 < D.room f j b := lt_of_le_of_ne (by linarith) (Ne.symm hr)
  exact ⟨⟨div_nonneg (sub_nonneg.mpr hl) ht.le,(div_le_iff₀ ht).mpr (by linarith)⟩,
    div_mul_cancel₀ _ hr⟩

theorem topup_valid {C : J → ℝ} (hf : D.Funded u w f) (h : D.Fits f C) :
    D.Funded u w (D.topup f C) ∧
    (∀ j b, D.creditC (D.topup f C) j b = C j) ∧
    ∀ j, D.activeCost (D.topup f C) j = (D.baseCost f j+C j)/2 := by
  obtain ⟨hl,ht⟩ := D.addPayment_ok hf.range (fun j b => (D.level_bounds h j b).1)
  refine ⟨D.more_funds hf hl ht,?_,?_⟩
  · intro j b
    rw [topup,D.credit_update,(D.level_bounds h j b).2]
    ring
  · intro j
    rw [topup,D.charge_update,(D.level_bounds h j true).2,(D.level_bounds h j false).2,baseCost]
    ring

def weightFactor := (1+T+V)*Cover.pHat

def markBudget (j : J) :=
  12*((1+T+V)*(7/12)-weightFactor)-4*T*D.collapse j-V*D.markCap j

def slotNeed (j : J) :=
  48*(weightFactor-13/24-(T+V)/2)-4*T*(2*D.collapse j+D.gain j)-
  2*V*(D.bias j+D.markCap j-D.jointCap j)

def initialLimit (j : J) := 2*D.markBudget j-D.slotNeed j

def offset (j : J) (m r t : ℝ) :=
  D.delta j (D.markCap j) m (max r 0+max t 0)

def targetC (f : Payments J A) (m r t : J → ℝ) (j : J) :=
  2*D.markBudget j-D.baseCost f j + 2*V*D.offset j (m j) (r j) (t j)

theorem limit_eq (j : J) :
    D.initialLimit j =
      24*((1+T+V)*(7/12)-weightFactor)-48*(weightFactor-13/24-(T+V)/2)
      +4*T*D.gain j+2*V*(D.bias j-D.jointCap j) := by
  unfold initialLimit markBudget slotNeed
  ring

theorem pos_mark (j : J) (m s Q : ℝ)
    (he : Q = D.markBudget j + V*s) :
    m*(7/12-Q/12)+T*(m*(7/12-D.collapse j/3))+
      V*(m*(7/12-D.markCap j/12)) - weightFactor*m = -V*m*s/12 := by
  rw [he]
  unfold markBudget
  ring

theorem one_slot (hh : D.Distinct) (g : D.Regular) (j : J) (a C v : ℝ)
    (hlo : D.slotNeed j + 2*V*v ≤ C) (hhi : C ≤ 3/2) :
    weightFactor*a + V*(max a 0)*v/24 ≤
      a*(ordinaryPrice a+C/48) +
      T*(a*(1/2+(2*D.collapse j+D.gain j)/12)) +
      V*(max a 0*(1/2+(D.bias j + D.markCap j - D.jointCap j)/24)+min a 0*(7/12)) := by
  by_cases h : 0 ≤ a
  · rw [max_eq_left h,min_eq_right h,ordinaryPrice,ite_eq_left h]
    unfold slotNeed at hlo
    linarith only [mul_le_mul_of_nonneg_left hlo h]
  · have ha := (lt_of_not_ge h).le
    rw [max_eq_right ha,min_eq_left ha,ordinaryPrice,ite_eq_right h]
    have hu : 1/2+(2*D.collapse j+D.gain j)/12 ≤ 7/12 := by
      rw [← (D.uniform_prices hh g.complete j true).2]
      exact D.slot_upper 0 (fun _ => fair) _ _
    have h₁ := mul_le_mul_of_nonpos_left hu ha
    have h₂ := mul_le_mul_of_nonpos_left hhi ha
    unfold weightFactor Cover.pHat T V
    linarith only [ha,h₁,h₂]

theorem covered (hh : D.Distinct) (g : D.Regular) (j : J) (m r t : ℝ)
    (h₀ : D.activeCost f j = D.markBudget j+V*D.offset j m r t)
    (h₁ : ∀ b, D.slotNeed j+2*V*D.offset j m r t ≤ D.creditC f j b)
    (h₂ : ∀ b, D.creditC f j b ≤ 3/2) :
    D.requiredPrice j m r t ≤ D.balance f j m r t := by
  have hl := D.one_slot hh g j r _ _ (h₁ true) (h₂ true)
  have hr := D.one_slot hh g j t _ _ (h₁ false) (h₂ false)
  have hm := D.pos_mark j m _ _ h₀
  unfold requiredPrice balance thirdPrice
  unfold weightFactor offset at hl hr hm
  linarith only [hl,hr,hm]

theorem initial_ok (hh : D.Distinct) (g : D.Regular) (m r t : J → ℝ)
    (hf : D.Funded u (coefficients r t) f)
    (hc : ∀ j, D.baseCost f j ≤ D.initialLimit j)
    (hfit : D.Fits f (D.targetC f m r t))
    (hhi : ∀ j, D.targetC f m r t j ≤ 3/2) :
    D.Funded u (coefficients r t) (D.topup f (D.targetC f m r t)) ∧
      ∀ j, D.requiredPrice j (m j) (r j) (t j) ≤
        D.balance (D.topup f (D.targetC f m r t)) j (m j) (r j) (t j) := by
  obtain ⟨h₀,he,ht⟩ := D.topup_valid hf hfit
  refine ⟨h₀,fun j => D.covered hh g j _ _ _ ?_ ?_ ?_⟩
  · rw [ht,targetC]
    ring
  · intro b
    rw [he,targetC]
    have h := hc j
    rw [initialLimit] at h
    linarith only [h]
  · exact fun b => (he j b).le.trans (hhi j)

theorem mean_mono {f g : Draw J A} (h : ∀ x s, f x s ≤ g x s) : D.mean f ≤ D.mean g := by
  apply D.ev_mono 0 (fun _ => fair)
  intro x
  exact div_le_div_of_nonneg_right (sum_le_sum fun s _ => h x s) samples_pos.le

theorem nonneg_base (hf : Bounded f) (j : J) : 0 ≤ D.baseCost f j := by
  have le (b : Bool) : D.creditC f j b ≤
      8*D.mean (fun x s => miss (D.mark j) x * f j b x s) := by
    rw [creditC,← D.mean_mul,← D.mean_mul]
    apply D.mean_mono
    intro x s
    have hf' := (hf j b x s).1
    unfold dir miss ind
    split_ifs <;> linarith only [hf']
  have he : D.activeCost f j =
      2*(D.mean (fun x s => miss (D.mark j) x*f j true x s) +
      D.mean (fun x s => miss (D.mark j) x*f j false x s)) := by
    simp only [activeCost,mul_add,D.mean_add]
  rw [baseCost,he]
  linarith only [le true,le false]

omit [Fintype J] in
theorem offset_bounds (j : J) (m r t : ℝ) :
    0 ≤ D.offset j m r t ∧ D.offset j m r t ≤ 1/2 := by
  unfold offset delta
  split
  · by_cases hd : D.Double j
    · have hr : D.Represented (D.mark j) := by
        obtain ⟨i,k,l,b,d,e,hk,_,he,_⟩ := hd
        exact ⟨i,k,b,d,hk,he⟩
      norm_num [markCap,hd,capL,hr,eta,b₃,sig]
    · by_cases h : D.Represented (D.mark j) <;>
        norm_num [markCap,hd,capL,h,b₁,b₀,lowQ,q,eta]
  · norm_num

theorem markBudget_upper (j : J) : D.markBudget j ≤ 3/5 := by
  have hc : 0 ≤ D.collapse j :=
    mul_nonneg (by norm_num) (D.loss_nonneg 0 (fun _ => fair) (D.mark j))
  unfold markBudget markCap weightFactor Cover.pHat T V
  split_ifs <;> norm_num [b₃,b₁,b₀,sig,eta] <;> linarith only [hc]

theorem target_upper (hf : Bounded f) (m r t : J → ℝ) (j : J) :
    D.targetC f m r t j ≤ 3/2 := by
  rw [targetC,V]
  linarith only [D.nonneg_base hf j,D.markBudget_upper j,
    (D.offset_bounds j (m j) (r j) (t j)).2]

theorem numeric_budget (hh : D.Distinct) (g : D.Regular) (j : J) :
    (if D.Double j then (57/100:ℝ) else 1/2) ≤ D.markBudget j ∧
    (if D.Double j then (475/1000:ℝ) else if D.Represented (D.mark j) then
      454/1000 else 1/2) + (11/20)*D.gain j ≤ D.initialLimit j := by
  have hu := D.uniform_cap hh g.complete j
  rw [D.limit_eq]
  by_cases hd : D.Double j
  · have hr : D.Represented (D.mark j) := by
      obtain ⟨i,k,l,b,d,e,hk,_,he,_⟩ := hd
      exact ⟨i,k,b,d,hk,he⟩
    rw [markBudget,D.uniform_double j hd]
    norm_num [hd,markCap,jointCap,bias,hr,D₃,b₃,eta,sig,T,V,weightFactor,Cover.pHat]
    linarith
  · by_cases hr : D.Represented (D.mark j) <;>
      norm_num [hd,markBudget,markCap,jointCap,bias,hr,D₁,D₀,b₁,b₀,highS,lowQ,eta,q,sig,
        T,V,weightFactor,Cover.pHat] <;> constructor <;> linarith only [hu]

/-- For a preliminary payment rule supported only on the negative
orientation, the B debit is the part of the cost not returned as slot
credit. The single coefficient Q controls both C orientations. -/
def negative (q : J → Draw J A) : Payments J A :=
  fun j b x s => if s j = b then 0 else q j x s

def Bmean (q : J → Draw J A) (j : J) :=
  4 * D.mean (fun x s => miss (D.mark j) x*(1-miss (D.value j true) x)*q j x s)

theorem neg_base (q : J → Draw J A) (j : J) :
    D.baseCost (negative q) j = D.Bmean q j := by
  let t (b : Bool) (x : Mask A) (s : J → Bool) :=
    miss (D.value j b) x*miss (D.mark j) x*D.dir j b x s*negative q j b x s
  have he (x : Mask A) (s : J → Bool) :
      miss (D.mark j) x*(1-miss (D.value j true) x)*q j x s =
        miss (D.mark j) x*(negative q j true x s+negative q j false x s)
          + (t true x s+t false x s) := by
    unfold t
    by_cases h : x (D.mark j) = 0
    · rw [D.miss_same j false h]
      by_cases he : x (D.value j true) = 0 <;> cases hs : s j <;> simp [dir,negative,hs,h,miss,ind,he]
    · simp [miss,ind,h]
  unfold Bmean
  simp only [he,D.mean_add]
  unfold baseCost activeCost creditC t
  ring

theorem cFrequency (hh : D.Distinct) (g : D.Regular) (j : J) (b : Bool) :
    D.mean (fun x s => ind (D.Cneg j b x s)) = 1/8 := by
  have h (x : Mask A) (s : J → Bool) :
      ind (D.Cneg j b x s) = 1/2*miss (D.value j b) x -
      1/2*(miss (D.value j b) x*D.dir j b x s) := by
    by_cases hm : x (D.mark j) = 0 <;> by_cases hv : x (D.value j b) = 0 <;>
      by_cases hs : s j = b <;> norm_num [miss,ind,dir,Cneg,hm,hv,hs]
  simp only [h,D.mean_sub,D.mean_mul,D.dir_mean hh g]
  rw [D.mean_ignore,D.miss_mean,D.fair_coeff (D.top j b) (D.bound j)]
  norm_num

theorem neg_room (hh : D.Distinct) (g : D.Regular) (q : J → Draw J A) (j : J) (b : Bool) :
    D.creditC (negative q) j b + D.room (negative q) j b = 2 := by
  have he (x : Mask A) (s : J → Bool) :
      ind (D.Cneg j b x s)*(2-negative q j b x s) =
        2*ind (D.Cneg j b x s) +
        miss (D.value j b) x*miss (D.mark j) x*D.dir j b x s*negative q j b x s := by
    by_cases hm : x (D.mark j) = 0 <;> by_cases hv : x (D.value j b) = 0 <;>
      by_cases hs : s j = b <;> simp [miss,ind,dir,Cneg,hm,hv,hs,negative]; ring
  simp only [room,he,D.mean_add,D.mean_mul,D.cFrequency hh g,creditC]
  ring

/-- A purely local, coefficient-independent way to fund the donors.
The charges depend on the uniform mask and orientation. -/
def Pays (q : J → Draw J A) : Prop :=
  (∀ u w, D.Funded u w (negative q)) ∧
  (∀ j, D.Bmean q j ≤ D.initialLimit j) ∧
  (∀ j b, D.Bmean q j + D.creditC (negative q) j b ≤ 2*D.markBudget j)

theorem payments_of_charge (hh : D.Distinct) (g : D.Regular)
    {q : J → Draw J A} (hq : D.Pays q) : D.PaymentsTarget := by
  intro u r t m _ _ _
  have hf := hq.1 u (coefficients r t)
  apply Exists.intro (D.topup (negative q) (D.targetC (negative q) m r t))
  apply D.initial_ok hh g m r t hf
  · exact fun j => by rw [D.neg_base]; exact hq.2.1 j
  · intro j b
    constructor
    · rw [targetC,D.neg_base]
      have hv : 0 ≤ V := by norm_num [V]
      linarith only [hq.2.2 j b,mul_nonneg hv (D.offset_bounds j (m j) (r j) (t j)).1]
    · rw [D.neg_room hh g]
      exact (D.target_upper hf.range m r t j).trans (by norm_num)
  · exact D.target_upper hf.range m r t

variable [Fintype I]

theorem first_of_charge (hh : D.Distinct) (g : D.Regular)
    {q : J → Draw J A} (hq : D.Pays q) : D.FirstTarget :=
  D.first_of_payments hh g (D.payments_of_charge hh g hq)

end System
end Reservations.Selection
