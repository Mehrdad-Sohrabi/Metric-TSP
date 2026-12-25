import Reservations.Coalesce

/-!
# Constructing donor panels from payments

Measure error in units of 1/6 above the individual floor. Then four-row
tests cost two units, and five-row tests cost one. A positive retained
nonslot supplies three halves, so a four-row test with one nonslot needs
only half a unit from the remaining slots.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity
set_option maxHeartbeats 1000000

variable {I J A : Type} [AddCommGroup A] [Module F A]
namespace System
variable (D : System I J A)

theorem unique_slot (hh : D.Distinct) {j k : J} {b d : Bool}
    (he : D.value j b = D.value k d) : j = k ∧ b = d := by
  have ht := congrArg D.height he
  rw [D.slot_height,D.slot_height] at ht
  obtain rfl := D.inj ht
  refine ⟨rfl,?_⟩
  cases b <;> cases d <;> first | rfl | exact (D.partners_ne hh _ he).elim |
    exact (D.partners_ne hh _ he.symm).elim

def byRow {W : Type} (slot : J → Bool → W) (other : A → W) (a : A) : W :=
  if h : D.slotRow a then slot h.choose h.choose_spec.choose else other a

theorem by_slot (hh : D.Distinct) {W : Type} (slot : J → Bool → W) (other : A → W)
    (j : J) (b : Bool) : D.byRow slot other (D.value j b) = slot j b := by
  have h : D.slotRow (D.value j b) := ⟨j,b,rfl⟩
  unfold byRow
  rw [dite_eq_left h]
  obtain ⟨he,hb⟩ := D.unique_slot hh h.choose_spec.choose_spec
  exact congrArg₂ slot he.symm hb.symm

theorem by_other {W : Type} (slot : J → Bool → W) (other : A → W) {a : A}
    (h : ¬D.slotRow a) : D.byRow slot other a = other a := dite_eq_right h

def preferred (x : Mask A) (s : J → Bool) :=
  D.byRow (fun j b => decide (x (D.mark j) ≠ 0 ∨ s j = b)) (fun _ => true)

def positiveOrd (u : I → ℝ) (a : A) := ∃ i, D.raw i = a ∧ 0 < u i

def payA (v : ℝ) : ℝ := if 0 ≤ v then 1 else 2

abbrev Payments (J A : Type) [AddCommGroup A] [Module F A] := J → Bool → Draw J A

def tariff (u : I → ℝ) (w : J → Bool → ℝ) (f : Payments J A)
    (x : Mask A) (s : J → Bool) :=
  D.byRow (fun j b => if x (D.mark j) = 0 then f j b x s else
    if x (D.value j b) = 0 then payA (w j b) else 2)
    (fun a => if x a = 0 ∧ D.positiveOrd u a then 3/2 else 2)

def build (u : I → ℝ) (w : J → Bool → ℝ) (f : Payments J A) : Plan J A :=
  fun x s => ⟨D.preferred x s,fun a => (5*D.tariff u w f x s a-1)/6⟩

theorem prefer_slot (hh : D.Distinct) (x : Mask A) (s : J → Bool) (j : J) (b : Bool) :
    D.preferred x s (D.value j b) = true ↔ x (D.mark j) ≠ 0 ∨ s j = b := by
  rw [preferred,D.by_slot hh,decide_eq_true_eq]

theorem pay_slot (hh : D.Distinct) (u : I → ℝ) (w : J → Bool → ℝ)
    (f : Payments J A) (x : Mask A) (s : J → Bool) (j : J) (b : Bool) :
    D.tariff u w f x s (D.value j b) =
      if x (D.mark j) = 0 then f j b x s else
        if x (D.value j b) = 0 then payA (w j b) else 2 := by
  rw [tariff,D.by_slot hh]

def Bounded (f : Payments J A) : Prop :=
  ∀ j b x s, 0 ≤ f j b x s ∧ f j b x s ≤ 2

variable {u : I → ℝ} {w : J → Bool → ℝ} {f : Payments J A}

theorem tariff_range (hf : Bounded f) (x : Mask A) (s : J → Bool) (a : A) :
    0 ≤ D.tariff u w f x s a ∧ D.tariff u w f x s a ≤ 2 := by
  unfold tariff byRow payA
  split <;> dsimp only <;> split_ifs <;> first | exact hf _ _ _ _ | norm_num

theorem prefer_not_slot (x : Mask A) (s : J → Bool) {a : A} (h : ¬D.slotRow a) :
    D.preferred x s a = true := D.by_other _ _ h

theorem tariff_not_slot (x : Mask A) (s : J → Bool) {a : A} (h : ¬D.slotRow a) :
    3/2 ≤ D.tariff u w f x s a := by
  rw [tariff,D.by_other _ _ h]
  split <;> norm_num

theorem forced_active (hh : D.Distinct) (x : Mask A) (s : J → Bool) (j : J)
    (hp : (D.build u w f x s).single (D.value j true))
    (hv : (D.build u w f x s).single (D.value j false)) : x (D.mark j) = 0 := by
  by_contra h
  have e (b : Bool) (hb : (D.build u w f x s).single (D.value j b)) :
      x (D.value j b) = 0 := by
    by_contra hn
    unfold Panel.single build at hb
    simp only [D.pay_slot hh,h,hn,↓reduceIte] at hb
    norm_num at hb
  apply h
  rw [← D.partner j true,map_add,e true hp,Bool.not_true,e false hv,zero_add]

theorem tariff_sum (hh : D.Distinct) (x : Mask A) (s : J → Bool) (j : J)
    (h : x (D.mark j) = 0) :
    (D.build u w f x s).pairSum D j = (5*(f j true x s+f j false x s)-2)/6 := by
  simp only [build,Panel.pairSum,D.pay_slot hh,h,↓reduceIte]
  ring

/-- Local constraints on actual active-slot payments. -/
structure Funded (u : I → ℝ) (w : J → Bool → ℝ) (f : Payments J A) : Prop where
  range : Bounded f
  four : ∀ (x : Mask A) s j a b, x (D.mark j) = 0 →
    D.Ordinary a → D.Ordinary b → a ≠ b → a+b = D.mark j →
    a ≠ D.value j true → a ≠ D.value j false →
    D.preferred x s a = D.preferred x s b →
    2 ≤ f j true x s + f j false x s + D.tariff u w f x s a + D.tariff u w f x s b
  five : ∀ (x : Mask A) s j a b c, x (D.mark j) = 0 →
    a ≠ b → a ≠ c → b ≠ c → a+(b+c) = D.mark j →
    D.slotRow a → D.slotRow b → D.slotRow c →
    Even (pop (D.preferred x s a)+pop (D.preferred x s b)+pop (D.preferred x s c)) →
    1 ≤ f j true x s+f j false x s + D.tariff u w f x s a +
      D.tariff u w f x s b+D.tariff u w f x s c

theorem local_funded (hh : D.Distinct) (hf : D.Funded u w f) (x : Mask A) (s : J → Bool) :
    (D.build u w f x s).Local D := by
  constructor
  · intro a
    have ht := D.tariff_range (u := u) (w := w) hf.range x s a
    simp only [build]
    constructor <;> linarith only [ht.1,ht.2]
  · intro a _ ha
    simp only [build]
    linarith only [D.tariff_not_slot (u := u) (w := w) (f := f) x s ha]
  · intro j hp hv
    have hm := D.forced_active hh x s j hp hv
    have htrue := D.prefer_slot hh x s j true
    have hfalse := D.prefer_slot hh x s j false
    change D.preferred x s _ ≠ D.preferred x s _
    cases e : s j <;> simp [hm,e] at htrue hfalse <;> simp [htrue,hfalse]
  · intro j a b ha hb hne he hn hn' hp hv _ _ hs
    have hm := D.forced_active hh x s j hp hv
    rw [D.tariff_sum hh x s j hm]
    simp only [build]
    linarith only [hf.four x s j a b hm ha hb hne he hn hn' hs]
  · intro j a b c ha hb hc hab hac hbc he hp hv hs _ _ _
    have hm := D.forced_active hh x s j hp hv
    rw [D.tariff_sum hh x s j hm]
    simp only [build]
    linarith only [hf.five x s j a b c hm hab hac hbc he ha hb hc hs]

theorem built (hh : D.Distinct) (hu : D.UnmarkedSupport u) (hu' : D.Single u)
    (hf : D.Funded u w f) : D.Donors (D.build u w f) u := by
  refine ⟨D.local_funded hh hf,?_,?_,?_⟩
  · intro x s j b hm
    simp only [build,D.prefer_slot hh,hm,ne_eq,not_true_eq_false,false_or]
  · intro x s j b hm _
    exact (D.prefer_slot hh x s j b).mpr (Or.inl hm)
  · intro x s i hi hx
    obtain ⟨k,_,ht,ho⟩ := hu i hi
    have hn : D.raw i ≠ 0 := by
      intro e
      have h := ht.2
      rw [e,map_zero] at h
      exact zero_ne_one h
    have ns : ¬D.slotRow (D.raw i) := by
      rintro ⟨j,b,he⟩
      rw [he] at ht
      have eq := D.unique_top (D.top j b) ht
      rw [(D.owner_eq _ _).mpr eq] at ho
      contradiction
    have hp : D.positiveOrd u (D.raw i) ↔ 0 ≤ u i := by
      constructor
      · rintro ⟨l,e,h⟩
        have he := hu' (show u l ≠ 0 from ne_of_gt h) hi e
        exact he ▸ h.le
      · intro h
        exact ⟨i,rfl,lt_of_le_of_ne h (Ne.symm hi)⟩
    simp only [build,Panel.row,D.prefer_not_slot x s ns,tariff,D.by_other _ _ ns,
      hp,hx,hn,↓reduceIte,true_and]
    split <;> norm_num

variable [Fintype J]

def activeCost (f : Payments J A) (j : J) :=
  2*D.mean (fun x s => miss (D.mark j) x*(f j true x s+f j false x s))

def creditC (f : Payments J A) (j : J) (b : Bool) :=
  -8*D.mean (fun x s => miss (D.value j b) x*miss (D.mark j) x*D.dir j b x s*f j b x s)

theorem active_price (hh : D.Distinct) (g : D.Regular) (j : J) :
    11/20-D.ownMean (D.build u w f) j/10 = 7/12-D.activeCost f j/12 := by
  have he (x : Mask A) (s : J → Bool) :
      miss (D.mark j) x * (D.build u w f x s).pairSum D j =
      5/6*(miss (D.mark j) x*(f j true x s+f j false x s))-1/3*miss (D.mark j) x := by
    by_cases h : x (D.mark j) = 0
    · rw [D.tariff_sum hh x s j h]
      ring
    · simp [miss,ind,h]
  unfold ownMean activeCost
  simp only [he,D.mean_sub,D.mean_mul]
  rw [D.mean_ignore,D.miss_mean,D.fair_mark hh g.complete]
  ring

theorem independent_A (hh : D.Distinct) (g : D.Regular) (j : J) (b : Bool) :
    D.mean (fun x _ => miss (D.value j b) x*(1-miss (D.mark j) x)) = 1/4 := by
  rw [D.mean_ignore,D.fair_draw (D.top j b) (D.bound j)
    (f := fun x => 1-miss (D.mark j) x) (fun k hk x => by
      dsimp only
      rw [D.earlier_miss (D.mark_lower j) k hk]),
    D.E_sub,D.E_const,D.miss_mean,D.fair_mark hh g.complete j]
  norm_num

theorem active_slot_price (hh : D.Distinct) (g : D.Regular) (j : J) (b : Bool) :
    23/40-D.slotMean (D.build u w f) j b/5 =
      ordinaryPrice (w j b)+D.creditC f j b/48 := by
  have he (x : Mask A) (s : J → Bool) :
      miss (D.value j b) x*D.dir j b x s*(D.build u w f x s).err (D.value j b) =
      5/6*(miss (D.value j b) x*miss (D.mark j) x*D.dir j b x s*f j b x s) +
      (5/6*payA (w j b))*(miss (D.value j b) x*(1-miss (D.mark j) x)) -
      1/6*(miss (D.value j b) x*D.dir j b x s) := by
    simp only [build,D.pay_slot hh]
    by_cases h : x (D.mark j) = 0
    · simp only [h,miss,ind,↓reduceIte]
      ring
    · by_cases hz : x (D.value j b) = 0 <;>
        simp only [h,hz,miss,ind,dir,↓reduceIte,false_and] <;> ring
  unfold slotMean creditC
  simp only [he,D.mean_sub,D.mean_add,D.mean_mul,D.dir_mean hh g,D.independent_A hh g]
  unfold payA ordinaryPrice
  split <;> ring


def balance (f : Payments J A) (j : J) (m r t : ℝ) :=
  m*(7/12-D.activeCost f j/12) + r*(ordinaryPrice r+D.creditC f j true/48) +
    t*(ordinaryPrice t+D.creditC f j false/48)

def coefficients (r t : J → ℝ) (j : J) (b : Bool) := if b then r j else t j

theorem priced (hh : D.Distinct) (g : D.Regular) (r t : J → ℝ) (m : ℝ) (j : J) :
    D.donorPrice (D.build u (coefficients r t) f) j m (r j) (t j) =
      D.balance f j m (r j) (t j) := by
  rw [donorPrice,D.active_price hh g,D.active_slot_price hh g,D.active_slot_price hh g]
  rfl

variable [Fintype I]

def PaymentsTarget : Prop :=
  ∀ (u : I → ℝ) (r t m : J → ℝ), D.UnmarkedSupport u → D.Single u →
    (∀ j, 0 ≤ m j) →
    ∃ f : Payments J A, D.Funded u (coefficients r t) f ∧
      ∀ j, D.requiredPrice j (m j) (r j) (t j) ≤ D.balance f j (m j) (r j) (t j)

omit [Fintype I] in
theorem single_of_payments (hh : D.Distinct) (g : D.Regular)
    (h : D.PaymentsTarget) : D.SingleDonors := by
  intro u r t m hu huni hm
  obtain ⟨f,hf,hw⟩ := h u r t m hu huni hm
  exact ⟨_,D.built hh hu huni hf,fun j => by rw [D.priced hh g]; exact hw j⟩

theorem first_of_payments (hh : D.Distinct) (g : D.Regular)
    (h : D.PaymentsTarget) : D.FirstTarget :=
  D.first_of_single_donors hh g (D.single_of_payments hh g h)

end System
end Reservations.Selection
