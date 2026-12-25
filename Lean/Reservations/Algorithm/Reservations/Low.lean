import Reservations.Sites

/-!
# Low-site interpolation

We can avoid splitting the excess intervals at the moving head bonus knots.
Within a fixed head row the loss of the member credit, including the bonus,
is smaller than the increase in Dlow. We interpolate only the partner excess.
-/
namespace Reservations.Sites.Low
open Excess Interpolation
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def rateGain := P*(1+u-2*ds)-ωb+1/v-2*d-σ
def excessGain := Br-d-P*ds/2

theorem data :
    54.4 ≤ rateGain ∧ 2.48 ≤ excessGain ∧
    0 ≤ γ ∧ γ ≤ 0.5 ∧ Ss+3*γ/2 ≤ 2.43 ∧ 0 ≤ φ ∧ 0 ≤ σ ∧
    0 ≤ cQ ∧ 0 ≤ q ∧ 2*cQ*q+3*cQ ≤ 8.36 ∧
    3*γ/2+8.36+σ*(1+q) ≤ 9.2 ∧ slope ≤ 35.5 ∧
    κ < zc ∧ κ < fH ∧ 0 ≤ y ∧ y ≤ aH ∧ aH ≤ 1 ∧
    τ ≤ y ∧ y > fH ∧ aH < zc ∧ 0 ≤ Aτ ∧ 0 < ds ∧
    ds*(y+1)/2 ≤ w f := by decide +kernel

structure Interval (z l j : Rat) : Prop where
  low : f ≤ z
  high : z ≤ κ
  lower : 0 ≤ l
  order : l ≤ j
  upper : j ≤ y
  ass : assigned l = assigned j
  liftEq : liftAmount l = liftAmount j

def linearPrice (z E : Rat) :=
  P * (w z-ds*E/2) + Br*E + ωb*(1-z) + Aτ*min E τ - LN
    - (2+(ρ+B-z)/v+2*d*(1+z)-ω*h) - d*E + σ*(1-z-θ)

theorem lowLinear (z E : Rat) (hz : f ≤ z) (hu : z ≤ κ) (hE : E ≤ y+1) :
    Dlow z E = linearPrice z E := by
  have h₁ : κ < zc := by decide +kernel
  have h₂ : κ < fH := by decide +kernel
  have hs : 0 < ds := by decide +kernel
  have hm : ds*(y+1)/2 ≤ w f := by decide +kernel
  have hx := rateIncreasing _ _ hz
  have he := Rat.mul_le_mul_of_nonneg_left hE (Rat.le_of_lt hs)
  have hh : h ≤ posPart (1-z-θ) := by
    unfold h posPart; grind
  unfold Dlow D A₀ linearPrice
  rw [pos (show 0 ≤ w z-ds*E/2 by grind), neg (show ds*E/2-w z ≤ 0 by grind),
      minL hh, ite_eq_right (show ¬zc ≤ z by grind), Rat.mul_zero, Rat.add_zero,
      show ∀ x : Rat, x-0=x by intro x; grind]

private theorem priceDiff (P u D Br w A LN ρ B v d ω h σ θ x y a b X Y : Rat) :
    (P*((1+u)*y-D*(1+2*y)-D*b/2)+Br*b+w*(1-y)+A*Y-LN-
      (2+(ρ+B-y)/v+2*d*(1+y)-ω*h)-d*b+σ*(1-y-θ)) -
    (P*((1+u)*x-D*(1+2*x)-D*a/2)+Br*a+w*(1-x)+A*X-LN-
      (2+(ρ+B-x)/v+2*d*(1+x)-ω*h)-d*a+σ*(1-x-θ)) =
    (P*(1+u-2*D)-w+1/v-2*d-σ)*(y-x)+(Br-d-P*D/2)*(b-a)+A*(Y-X) := by
  simp only [Rat.div_def]
  grind

private theorem pricePay (x y a b dz de A X Y : Rat)
    (hz : 0 ≤ dz) (he : 0 ≤ de) (ha : 0 ≤ A) (hm : X ≤ Y)
    (h₁ : 54.4 ≤ a) (h₂ : 2.48 ≤ b)
    (hd : y-x = a*dz + b*de + A*(Y-X)) :
    x+54.4*dz+2.48*de ≤ y := by
  have := Rat.mul_le_mul_of_nonneg_right h₁ hz
  have := Rat.mul_le_mul_of_nonneg_right h₂ he
  have := Rat.mul_nonneg ha (show 0 ≤ Y-X by grind)
  grind

theorem priceGain (z a b : Rat) (hz : f ≤ z) (hu : z ≤ κ) (he : a ≤ b)
    (hb : b ≤ y+1) :
    Dlow f a + 54.4*(z-f) + 2.48*(b-a) ≤ Dlow z b := by
  have hf : f ≤ κ := Rat.le_trans hz hu
  rw [lowLinear f a (by grind) hf (Rat.le_trans he hb), lowLinear z b hz hu hb]
  exact pricePay _ _ rateGain excessGain _ _ Aτ (min a τ) (min b τ) (by grind)
    (by grind) (by decide +kernel) (by grind) data.1 data.2.1
    (priceDiff P u ds Br ωb Aτ LN ρ B v d ω h σ θ f z a b _ _)

private theorem bonusPay (g φ a j l s h h' dz : Rat)
    (hg : 0 ≤ g) (hg' : g ≤ 0.5) (hs : s+3*g/2 ≤ 2.43)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ φ) (hj : l ≤ j)
    (hz : 0 ≤ dz) (hdiff : h-h' = dz) :
    g*(φ*l+a*posPart (h-(3+φ)*l))/2 - s*l -
      0.25*dz - 2.43*(j-l) ≤ g*(φ*j+a*posPart (h'-(3+φ)*j))/2 - s*j := by
  have he : 0 ≤ j-l := by grind
  have hn := Rat.mul_nonneg hp he
  have hδ : posPart (h-(3+φ)*l) - posPart (h'-(3+φ)*j) ≤ dz+(3+φ)*(j-l) := by
    unfold posPart; grind
  have h₁ := Rat.mul_le_mul_of_nonneg_left hδ ha
  have h₂ := Rat.mul_le_mul_of_nonneg_right ha' (show 0 ≤ dz+(3+φ)*(j-l) by grind)
  have h₃ := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h₁ h₂) hg
  have := Rat.mul_le_mul_of_nonneg_right hg' hz
  have := Rat.mul_le_mul_of_nonneg_right hs he
  grind

theorem bonusGain (z l j a H H' : Rat) (hi : Interval z l j) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hd : H-H' = z-f) :
    bonus a l H - Ss*l - 0.25*(z-f) - 2.43*(j-l) ≤ bonus a j H' - Ss*j := by
  have hz := hi.low
  exact bonusPay γ φ a j l Ss H H' (z-f) data.2.2.1 data.2.2.2.1
    data.2.2.2.2.1 ha hb data.2.2.2.2.2.1 hi.order (by grind) hd

private theorem lambdaBound (c q a e z f : Rat) (hz : f ≤ z) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hq : 0 ≤ q) (hr : 2*c*q+3*c ≤ 8.36) :
    max (c*q*z) (2*c*q*z-(c-a)*(1-3*z-e)) ≤
      max (c*q*f) (2*c*q*f-(c-a)*(1-3*f-e)) + 8.36*(z-f) := by
  have h := Rat.mul_nonneg hc hq
  have h₁ := Rat.mul_le_mul_of_nonneg_right hr (show 0 ≤ z-f by grind)
  have := Rat.mul_nonneg ha (show 0 ≤ z-f by grind)
  have := Rat.mul_le_mul_of_nonneg_right (show c*q ≤ 8.36 by grind) (show 0 ≤ z-f by grind)
  grind

theorem lambdaGain (z a e : Rat) (hz : f ≤ z) (ha : 0 ≤ a) :
    Clambda z a e ≤ Clambda f a e + 8.36*(z-f) :=
  lambdaBound cQ q _ _ _ _ hz ha (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem paGain (g s q x z a b : Rat)
    (hz : x ≤ z) (hb : b ≤ a+8.36*(z-x))
    (hr : 3*g/2+8.36+s*(1+q) ≤ 9.2) :
    3*g*(1-x)/2-a+s*(1-x-q*x) - 9.2*(z-x) ≤ 3*g*(1-z)/2-b+s*(1-z-q*z) := by
  have := Rat.mul_le_mul_of_nonneg_right hr (show 0 ≤ z-x by grind)
  grind

theorem PaGain (z : Rat) (hz : f ≤ z) : Pa f - 9.2*(z-f) ≤ Pa z :=
  paGain γ σ q f z _ _ hz (lambdaGain z γ y hz (by decide +kernel)) (by decide +kernel)

/-! ## Growth of the member credits -/

private theorem payOther (g s q z x e a b l k : Rat) (hz : x ≤ z)
    (hg : g ≤ 0.5) (hr : 3*g/2 + 8.36 + s*(1+q) ≤ 9.2)
    (hg₀ : 0 ≤ g) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hb : b ≤ a+8.36*(z-x)) :
    (min e (k+(g*(1-x)-a)) - 9.2*(z-x) ≤ min e (k+(g*(1-z)-b))) ∧
    (min (g*(1-x)+l) (3*g*(1-x)/2-a+s*(1-x-q*x)) - 9.2*(z-x) ≤
      min (g*(1-z)+l) (3*g*(1-z)/2-b+s*(1-z-q*z))) ∧
    (min (g*(1-x)/2+l) (g*(1-x)-a+s*(1-x-q*x)) - 9.2*(z-x) ≤
      min (g*(1-z)/2+l) (g*(1-z)-b+s*(1-z-q*z))) := by
  have hd : 0 ≤ z-x := by grind
  have := Rat.mul_le_mul_of_nonneg_right hr hd
  have := Rat.mul_le_mul_of_nonneg_right hg hd
  have := Rat.mul_nonneg hg₀ hd
  have := Rat.mul_nonneg hs hd
  have := Rat.mul_nonneg (Rat.mul_nonneg hs hq) hd
  grind

def other (mix : Bool) (z j e : Rat) :=
  if mix then min (γ*(1-z) + liftAmount j) (3*γ*(1-z)/2 - Clambda z (3*γ/4) e + chosen z)
  else min (γ*(1-z)/2 + liftAmount j) (Pb z e + chosen z)

theorem otherGain (mix : Bool) (z l j e : Rat) (hi : Interval z l j) :
    other mix f l e - 9.2*(z-f) ≤ other mix z j e := by
  unfold other
  rw [hi.liftEq]
  have h (a : Rat) (ha : 0 ≤ a) := payOther γ σ q z f G _ _ (liftAmount j) G₂credit hi.low
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (lambdaGain z a e hi.low ha)
  cases mix
  · exact (h (γ/2) (by decide +kernel)).2.2
  · exact (h (3*γ/4) (by decide +kernel)).2.1

theorem partnerGain (z e : Rat) (hz : f ≤ z) :
    min G (G₂credit + Pb f e) - 9.2*(z-f) ≤ min G (G₂credit + Pb z e) :=
  (payOther γ σ q z f G _ _ 0 G₂credit hz (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (lambdaGain z (γ/2) e hz (by decide +kernel))).1

private theorem twoCompare (D D' z x b b' s A A' j l n n' : Rat)
    (hp : D+54.4*(z-x)+2.48*(2*j-2*l) ≤ D')
    (hb : b-s*l-0.25*(z-x)-2.43*(j-l) ≤ b'-s*j)
    (ha : A-9.2*(z-x) ≤ A') (_hz : x ≤ z) (hj : l ≤ j) (hn : n ≤ n') :
    D+2*(A+b-s*l)+n+35.5*(z-x) ≤ D'+2*(A'+b'-s*j)+n' := by grind

private theorem halfGain (g k z x : Rat) (hz : x ≤ z) (hg : g ≤ 0.5) :
    g*(1-x)/2+k-9.2*(z-x) ≤ g*(1-z)/2+k := by
  have := Rat.mul_le_mul_of_nonneg_right hg (show 0 ≤ z-x by grind)
  grind

private theorem minMono (a b x y : Rat) (h : x ≤ y) : min a (b+x) ≤ min a (b+y) := by grind

theorem twoNeedyGain (z l j a : Rat) (hi : Interval z l j) (ha : 0 ≤ a) (hb : a ≤ 1) :
    twoNeedy f l a + 35.5*(z-f) ≤ twoNeedy z j a := by
  have hy : y ≤ 1 := by decide +kernel
  have hj := hi.order
  have hju := hi.upper
  have hp := priceGain z (2*l) (2*j) hi.low hi.high (by grind) (by grind)
  have hn : needy l ≤ needy j := by
    have := Rat.mul_le_mul_of_nonneg_left hj (by decide +kernel : 0 ≤ γ)
    exact minMono _ _ _ _ this
  exact twoCompare _ _ z f _ _ Ss _ _ j l _ _ hp
    (bonusGain z l j a (1-f-θ+η₀) (1-z-θ+η₀) hi ha hb (by grind))
    (halfGain γ g₀ z f hi.low (by decide +kernel)) hi.low hj hn

theorem twoAssignedGain (z l j a : Rat) (hi : Interval z l j) (ha : 0 ≤ a) (hb : a ≤ 1) :
    twoAssigned f l a + 35.5*(z-f) ≤ twoAssigned z j a := by
  have hy : y ≤ 1 := by decide +kernel
  have hj := hi.order
  have hju := hi.upper
  have hp := priceGain z (2*l) (2*j) hi.low hi.high (by grind) (by grind)
  exact twoCompare _ _ z f _ _ Ss _ _ j l _ _ hp
    (bonusGain z l j a (1-f) (1-z) hi ha hb (by grind))
    (PaGain z hi.low) hi.low hj (by rw [hi.ass]; grind)

private theorem oneCompare (D D' z x b b' s A A' j l e C C' O O' T H K : Rat)
    (hp : D+54.4*(z-x)+2.48*(j+e-(l+e)) ≤ D')
    (hb : b-s*l-0.25*(z-x)-2.43*(j-l) ≤ b'-s*j)
    (ha : A-9.2*(z-x) ≤ A') (hz : x ≤ z) (hj : l ≤ j) (hn : C ≤ C')
    (ho : O-9.2*(z-x) ≤ O') :
    D+A+b+H+C+O+K-s*l-T+35.5*(z-x) ≤ D'+A'+b'+H+C'+O'+K-s*j-T := by grind

private theorem creditMono (g l j e c : Rat) (hg : 0 ≤ g) (hj : l ≤ j) :
    min c (g*(l+e)/2) ≤ min c (g*(j+e)/2) := by
  have := Rat.mul_le_mul_of_nonneg_left hj hg
  grind

theorem oneAssignedGain (mix : Bool) (z l j a e : Rat) (hi : Interval z l j)
    (ha : 0 ≤ a) (hb : a ≤ 1) (he : e ≤ 1) :
    oneAssigned mix f l a e + 35.5*(z-f) ≤ oneAssigned mix z j a e := by
  have hj := hi.order
  have hju := hi.upper
  have hp := priceGain z (l+e) (j+e) hi.low hi.high (by grind) (by grind)
  have hh := oneCompare _ _ z f _ _ Ss _ _ j l e _ _ _ _
    (if mix then mixed e else Sh*e) 0.005 0 hp
    (bonusGain z l j a (1-f) (1-z) hi ha hb (by grind)) (PaGain z hi.low) hi.low hj
    (creditMono γ l j e 0.120 (by decide +kernel) hj) (otherGain mix z l j e hi)
  simp only [Rat.add_zero] at hh
  exact hh

theorem oneNeedyGain (mix : Bool) (z l j a e : Rat) (hi : Interval z l j)
    (ha : 0 ≤ a) (hb : a ≤ 1) (he : e ≤ 1) :
    oneNeedy mix f l a e + 35.5*(z-f) ≤ oneNeedy mix z j a e := by
  have hj := hi.order
  have hju := hi.upper
  have hp := priceGain z (l+e) (j+e) hi.low hi.high (by grind) (by grind)
  have hh := oneCompare _ _ z f _ _ Ss _ _ j l e _ _ _ _
    (if mix then mixed e else Sh*e) 0 (if mix then γ/5 else 0) hp
    (bonusGain z l j a (1-f) (1-z) hi ha hb (by grind))
    (halfGain γ 0 z f hi.low (by decide +kernel)) hi.low hj
    (creditMono γ l j e 0.084 (by decide +kernel) hj) (partnerGain z e hi.low)
  simp only [Rat.add_zero] at hh
  exact hh

/-! ## Concavity in the partner excess -/

local macro "low_aff" : tactic =>
  `(tactic| repeat' first | assumption | exact Aff.const _ | exact Aff.rate | apply Aff.add | apply Aff.sub | apply Aff.mul | apply Aff.mulR | apply Aff.div)

private theorem maxBelow {a : Arc} {x y : Rat → Rat} (hx : Below a x) (hy : Below a y) :
    Below a (fun z => max (x z) (y z)) := by
  have h₁ := blendMono a (show x a.lo ≤ max (x a.lo) (y a.lo) by grind)
    (show x a.hi ≤ max (x a.hi) (y a.hi) by grind)
  have h₂ := blendMono a (show y a.lo ≤ max (x a.lo) (y a.lo) by grind)
    (show y a.hi ≤ max (x a.hi) (y a.hi) by grind)
  unfold Below at *
  grind

theorem lambdaBelow (a : Arc) (x : Rat) : Below a (fun e => Clambda f x e) := by
  unfold Clambda
  apply maxBelow (Aff.const _).below
  apply Aff.below; low_aff

theorem partnerBelow (a : Arc) (mix : Bool) :
    Below a (fun e => if mix then mixed e else Sh*e) := by
  cases mix
  · exact (Aff.mul _ Aff.rate).below
  · simp only [ite_true, mixed]
    apply Below.add
    · simp only [Rat.div_def]
      have h (x k : Rat) : x*k = k*x := by grind
      simp only [show ∀ x : Rat, x * (2:Rat)⁻¹ = (2:Rat)⁻¹ * x from fun x => h x _]
      apply Below.mul; decide +kernel
      apply Below.mul; decide +kernel
      apply Below.add
      · apply Below.mul; decide +kernel
        apply maxBelow <;> apply Aff.below <;> low_aff
      · apply Aff.below; low_aff
    · apply Aff.below; low_aff

def priceAt (l e : Rat) :=
  P * (w f-ds*(l+e)/2) + Br*(l+e) + ωb*(1-f) + Aτ*τ - LN
    - (2+(ρ+B-f)/v+2*d*(1+f)-ω*h) - d*(l+e) + σ*(1-f-θ)

theorem linearPartner (l e : Rat) (hl : 0 ≤ l) (hl' : l ≤ y) (he : y ≤ e) (he' : e ≤ 1) :
    Dlow f (l+e) = priceAt l e := by
  have hτ : τ ≤ y := by decide +kernel
  rw [lowLinear _ _ (by grind) (by decide +kernel) (by grind)]
  unfold linearPrice
  rw [minR (show τ ≤ l+e by grind)]
  rfl

theorem priceAff (a : Arc) (l : Rat) (hl : 0 ≤ l) (hl' : l ≤ y) (he : y ≤ a.lo) :
    Aff a (fun e => Dlow f (l+e)) := by
  have ho := a.order
  have hu := a.upper
  obtain ⟨hx,hy⟩ := a.bounds
  simp only [Aff]
  rw [linearPartner l _ hl hl' he (by grind), linearPartner l _ hl hl' (by grind) hu,
      linearPartner l _ hl hl' (by grind) (by grind)]
  change Aff a (fun e => priceAt l e)
  unfold priceAt
  low_aff

theorem needyAbove (a : Arc) (l coeff : Rat) (mix : Bool)
    (hl : 0 ≤ l) (hl' : l ≤ y) (he : y ≤ a.lo) :
    Above a (fun e => oneNeedy mix f l coeff e) := by
  have hp := priceAff a l hl hl' he
  unfold oneNeedy
  apply Above.subBelow _ (partnerBelow a mix)
  apply Above.sub _ (Aff.const _)
  apply Above.add _ (Aff.const _).above
  apply Above.add
  · apply Above.add
    · apply Aff.above; low_aff
    · apply Above.minPair (Aff.const _).above; apply Aff.above; low_aff
  · apply Above.minPair (Aff.const _).above
    apply Above.add (Aff.const _).above
    exact Above.subBelow (Aff.const _).above (lambdaBelow a _)

theorem assignedAbove (a : Arc) (l coeff : Rat) (mix : Bool)
    (hl : 0 ≤ l) (hl' : l ≤ y) (he : y ≤ a.lo) :
    Above a (fun e => oneAssigned mix f l coeff e) := by
  have hp := priceAff a l hl hl' he
  simp only [oneAssigned]
  apply Above.subBelow _ (partnerBelow a mix)
  apply Above.sub _ (Aff.const _)
  apply Above.add
  · apply Above.add
    · apply Aff.above; low_aff
    · apply Above.minPair (Aff.const _).above; apply Aff.above; low_aff
  · cases mix <;> simp only [Bool.false_eq_true, ite_false, ite_true, Pb] <;>
      apply Above.minPair (Aff.const _).above <;>
      apply Above.add _ (Aff.const _).above <;>
      exact Above.subBelow (Aff.const _).above (lambdaBelow a _)

/-! ## Finding the active head-table row -/

def lookup (rows : List HeadRow) (j : Rat) : Rat × Rat :=
  match rows.find? (fun r => decide (j < r.hi)) with
  | none => (0,0)
  | some r => (fullCoeff r, r.assigned)

def coeff (j : Rat) := (lookup headRows j).1
def assignedCoeff (j : Rat) := (lookup headRows j).2

def intervalChecks (r : HeadRow) := decide (
    0 ≤ fullCoeff r ∧ fullCoeff r ≤ 1 ∧ 0 ≤ r.assigned ∧ r.assigned ≤ 1 ∧
    (r.hi ≤ 0.180 ∨ 0.180 ≤ r.lo) ∧
    (r.hi ≤ 0.23 ∨ 0.23 ≤ r.lo) ∧ (r.hi ≤ 0.240 ∨ 0.240 ≤ r.lo))

theorem cuts : headRows.all intervalChecks = true := by decide +kernel

def spans (x : Rat) : List HeadRow → Bool
 | [] => decide (x = 0.24)
 | r :: rs => decide (x = r.lo ∧ r.lo < r.hi) && spans r.hi rs

theorem complete : spans 0 headRows = true := by decide +kernel

theorem lookupHit (rs : List HeadRow) (x j : Rat) (hs : spans x rs = true)
    (hx : x ≤ j) (hj : j < 0.24) :
    ∃ r ∈ rs, x ≤ r.lo ∧ r.lo ≤ j ∧ j < r.hi ∧ lookup rs j = (fullCoeff r, r.assigned) := by
  induction rs generalizing x with
  | nil =>
    simp only [spans, decide_eq_true_eq] at hs
    grind
  | cons r rs ih =>
    simp only [spans, Bool.and_eq_true, decide_eq_true_eq] at hs
    by_cases h : j < r.hi
    · refine ⟨r, by simp, by grind, by grind, h, ?_⟩
      simp [lookup, List.find?, h]
    · obtain ⟨r',hr',hlo,hj₁,hj₂,hlook⟩ := ih r.hi hs.2 (by grind)
      refine ⟨r', by simp [hr'], by grind, hj₁, hj₂, ?_⟩
      simpa [lookup, List.find?, h] using hlook

structure Witness (z j l : Rat) : Prop where
  interval : Interval z l j
  fullLo : 0 ≤ coeff j
  fullHi : coeff j ≤ 1
  assignedLo : 0 ≤ assignedCoeff j
  assignedHi : assignedCoeff j ≤ 1
  tests : lowTest f l (coeff j) (assignedCoeff j) = true

theorem witness (z j : Rat) (hz : f ≤ z) (hu : z ≤ κ) (hj : 0 ≤ j) (hj' : j ≤ y) :
    ∃ l, Witness z j l := by
  by_cases h : j < 0.24
  · obtain ⟨r, hr, h₁, h₂, h₃, hlook⟩ := lookupHit headRows 0 j complete hj h
    have hc := List.all_eq_true.mp cuts r hr
    simp only [intervalChecks, decide_eq_true_eq] at hc
    have ht := List.all_eq_true.mp allLowRows_f r hr
    simp only [rowTest, Bool.and_eq_true] at ht
    have ha : assigned r.lo = assigned j := by unfold assigned; grind
    have hb : liftAmount r.lo = liftAmount j := by unfold liftAmount; grind
    refine ⟨r.lo, ⟨hz,hu,h₁,h₂,hj',ha,hb⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [coeff, assignedCoeff, hlook]
    · exact hc.1
    · exact hc.2.1
    · exact hc.2.2.1
    · exact hc.2.2.2.1
    · exact ht.1.1
  · have hnone : headRows.find? (fun r => decide (j < r.hi)) = none := by
      apply List.find?_eq_none.mpr
      intro r hr
      have hc := List.all_eq_true.mp cuts r hr
      have hhi : ∀ r ∈ headRows, r.hi ≤ 0.24 := by
        have hh : headRows.all (fun r => decide (r.hi ≤ 0.24)) = true := by decide +kernel
        simpa only [List.all_eq_true, decide_eq_true_eq] using hh
      have := hhi r hr
      simp [show ¬j < r.hi by grind]
    have hl : lookup headRows j = (0,0) := by simp [lookup, hnone]
    have ha : assigned 0.24 = assigned j := by unfold assigned; grind
    have hb : liftAmount 0.24 = liftAmount j := by unfold liftAmount; grind
    refine ⟨0.24, ⟨hz,hu,by decide +kernel,by grind,hj',ha,hb⟩, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [coeff, assignedCoeff, hl] <;> decide +kernel

/-! ## Low-site prices and mixing two different members -/

def bounds (z j : Rat) : Prop :=
  (0.01486+35.5*(z-f) < twoNeedy z j (coeff j)) ∧
  (0.00951+35.5*(z-f) < twoAssigned z j (assignedCoeff j)) ∧
  (∀ e, y ≤ e → e ≤ y+0.025 → 0.001039+35.5*(z-f) < oneNeedy true z j (coeff j) e) ∧
  (∀ e, y+0.025 ≤ e → e ≤ aH → 0.000171+35.5*(z-f) < oneNeedy false z j (coeff j) e) ∧
  (∀ e, y ≤ e → e ≤ yPlus → 0.000988+35.5*(z-f) < oneAssigned true z j (assignedCoeff j) e) ∧
  (∀ e, yPlus ≤ e → e ≤ aH → 0.000000200+35.5*(z-f) < oneAssigned false z j (assignedCoeff j) e)

private theorem strict {a b c h : Rat} (h₁ : a < b) (h₂ : b+h ≤ c) :
    a+h < c := by grind

theorem lowPrices (z j : Rat) (hz : f ≤ z) (hu : z ≤ κ) (hj : 0 ≤ j) (hj' : j ≤ y) :
    bounds z j := by
  obtain ⟨l, hi, ha, ha', hb, hb', ht⟩ := witness z j hz hu hj hj'
  simp only [lowTest, decide_eq_true_eq] at ht
  obtain ⟨tn, ta, nm₁, nm₂, nn₁, nn₂, am₁, am₂, an₁, an₂⟩ := ht
  have hl := hi.lower
  have hl' := Rat.le_trans hi.order hi.upper
  have hy : y > fH := by decide +kernel
  have haH : aH ≤ 1 := by decide +kernel
  have hyP : yPlus ≤ 1 := by decide +kernel
  have hyN : y+0.025 ≤ 1 := by decide +kernel
  refine ⟨strict tn (twoNeedyGain z l j _ hi ha ha'),
    strict ta (twoAssignedGain z l j _ hi hb hb'), ?_, ?_, ?_, ?_⟩
  · intro e he he'
    let s := segment y (y+0.025) e (Rat.le_of_lt hy) (by decide +kernel) hyN
      (.inl (by decide +kernel)) he he'
    have h := (needyAbove s l (coeff j) true hl hl' (by change y ≤ y; grind)).strict 0.001039 nm₁ nm₂
    exact strict h (oneNeedyGain true z l j _ e hi ha ha' (Rat.le_trans he' hyN))
  · intro e he he'
    let s := segment (y+0.025) aH e (by decide +kernel) (by decide +kernel) haH
      (.inl (by decide +kernel)) he he'
    have h := (needyAbove s l (coeff j) false hl hl' (by change y ≤ y+0.025; decide +kernel)).strict 0.000171 nn₁ nn₂
    exact strict h (oneNeedyGain false z l j _ e hi ha ha' (Rat.le_trans he' haH))
  · intro e he he'
    let s := segment y yPlus e (Rat.le_of_lt hy) (by decide +kernel) hyP
      (.inl (by decide +kernel)) he he'
    have h := (assignedAbove s l (assignedCoeff j) true hl hl' (by change y ≤ y; grind)).strict 0.000988 am₁ am₂
    exact strict h (oneAssignedGain true z l j _ e hi hb hb' (Rat.le_trans he' hyP))
  · intro e he he'
    let s := segment yPlus aH e (by decide +kernel) (by decide +kernel) haH
      (.inl (by decide +kernel)) he he'
    have h := (assignedAbove s l (assignedCoeff j) false hl hl' (by change y ≤ yPlus; decide +kernel)).strict 0.000000200 an₁ an₂
    exact strict h (oneAssignedGain false z l j _ e hi hb hb' (Rat.le_trans he' haH))

private theorem midpointLinear (z x y P w d B A ω N core σ t : Rat)
    (ha : 0 ≤ A) :
    (P*(w-d*(2*x)/2)+B*(2*x)+ω*(1-z)+A*min (2*x) t-N-core-σ*(2*x)) +
    (P*(w-d*(2*y)/2)+B*(2*y)+ω*(1-z)+A*min (2*y) t-N-core-σ*(2*y)) ≤
    2*(P*(w-d*(x+y)/2)+B*(x+y)+ω*(1-z)+A*min (x+y) t-N-core-σ*(x+y)) := by
  have hm : min (2*x) t + min (2*y) t ≤ 2*min (x+y) t := by grind
  have := Rat.mul_le_mul_of_nonneg_left hm ha
  grind only

theorem midpointPrice (z j k : Rat) (hz : f ≤ z) (hu : z ≤ κ) (hj : j ≤ y) (hk : k ≤ y) :
    Dlow z (2*j) + Dlow z (2*k) ≤ 2*Dlow z (j+k) := by
  have hy : y ≤ 1 := by decide +kernel
  have hm := midpointLinear z j k P (w z) ds Br Aτ ωb LN
    (2+(ρ+B-z)/v+2*d*(1+z)-ω*h) d τ (by decide +kernel)
  rw [lowLinear _ _ hz hu (by grind), lowLinear _ _ hz hu (by grind), lowLinear _ _ hz hu (by grind)]
  unfold linearPrice
  grind only

def member (isAssigned : Bool) (z j : Rat) :=
  if isAssigned then Pa z + bonus (assignedCoeff j) j (1-z) - Ss*j + assigned j / 2
  else γ*(1-z)/2 + g₀ + bonus (coeff j) j (1-z-θ+η₀) - Ss*j + needy j / 2

private theorem duplicated (a b u d s n : Rat) (ha : a ≤ b)
    (h : b+u < d+2*s+n) : a+u < d+2*(s+n/2) := by grind

private theorem average (a b c m n x : Rat) (ha : x < a + 2*m) (hb : x < b + 2*n)
    (h : a+b ≤ 2*c) : x < c+m+n := by grind

theorem memberBound (a : Bool) (z j : Rat) (hz : f ≤ z) (hu : z ≤ κ) (hj : 0 ≤ j) (hj' : j ≤ y) :
    0.00951+35.5*(z-f) < Dlow z (2*j) + 2*member a z j := by
  have ht := lowPrices z j hz hu hj hj'
  cases a
  · exact duplicated 0.00951 0.01486 _ _ _ _ (by decide +kernel) ht.1
  · exact duplicated 0.00951 0.00951 _ _ _ _ (by decide +kernel) ht.2.1

/-- Distinct excesses and all four combinations of assigned and needy
    members. Each last-column credit enters at half its value. -/
theorem mixedMembers (a b : Bool) (z j k : Rat) (hz : f ≤ z) (hu : z ≤ κ)
    (hj : 0 ≤ j) (hj' : j ≤ y) (hk : 0 ≤ k) (hk' : k ≤ y) :
    0.00951+35.5*(z-f) < Dlow z (j+k)+member a z j+member b z k := by
  exact average _ _ _ _ _ _ (memberBound a z j hz hu hj hj')
    (memberBound b z k hz hu hk hk') (midpointPrice z j k hz hu hj' hk')

/-! ## The second incoming direction -/

private theorem affineTest (l x r a b C : Rat) (hl : l ≤ x) (hr : x ≤ r)
    (h₁ : C < a*l+b) (h₂ : C < a*r+b) : C < a*x+b := by
  rcases (@Rat.le_total 0 a) with h | h
  · have := Rat.mul_le_mul_of_nonneg_left hl h
    grind
  · have := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ r-x by grind)
    grind

private theorem incomingLine (g a b l x r C : Rat)
    (hg : 0 ≤ g) (hb : 0 ≤ b) (hl : l ≤ x) (hr : x ≤ r)
    (h₁ : C < g*(a*(l+0.37)-b*posPart l))
    (h₂ : C < g*(a*(r+0.37)-b*posPart r)) :
    C < g*(a*(x+0.37)-b*posPart x) := by
  have hn := Rat.mul_nonneg hg hb
  have h₃ := Rat.mul_nonneg hn (show 0 ≤ posPart l by unfold posPart; grind)
  have h₄ := Rat.mul_nonneg hn (show 0 ≤ posPart r by unfold posPart; grind)
  have h₅ := Rat.mul_le_mul_of_nonneg_left (show l ≤ posPart l by unfold posPart; grind) hn
  have h₆ := Rat.mul_le_mul_of_nonneg_left (show r ≤ posPart r by unfold posPart; grind) hn
  rcases (@Rat.le_total 0 x) with h | h
  · have := affineTest l x r (g*a-g*b) (g*a*0.37) C hl hr (by grind only) (by grind only)
    rw [pos h]; grind
  · have := affineTest l x r (g*a) (g*a*0.37) C hl hr (by grind only) (by grind only)
    rw [neg h]; grind

private theorem translate (x y c : Rat) :
    x+0.37-c*y = x-c*y+0.37 := by grind

private theorem inputOrder (u z hi j m : Rat) (hz : z ≤ u) (hj : j ≤ hi)
    (hm : 0 ≤ m) : 1-u-m*hi ≤ 1-z-m*j := by
  have := Rat.mul_le_mul_of_nonneg_left hj hm
  grind

/-- The two-incoming-direction improvement at every eligible excess,
    including the jumps in the full and assigned head coefficients. -/
theorem incomingUpgrade (z j : Rat) (hz : f ≤ z) (hu : z ≤ κ)
    (hj : 0 ≤ j) (hju : j < 0.24) :
    liftAmount j < γ/2*(coeff j * (1-z+0.37-(3+φ)*j) -
      assignedCoeff j * posPart (1-z-(3+φ)*j)) := by
  obtain ⟨r,hr,_,hl,hu',hlook⟩ := lookupHit headRows 0 j complete hj hju
  have hc := List.all_eq_true.mp cuts r hr
  simp only [intervalChecks, decide_eq_true_eq] at hc
  have heq : liftAmount r.lo = liftAmount j := by unfold liftAmount; grind
  have h₁ := List.all_eq_true.mp allLowRows_κ r hr
  have h₂ := List.all_eq_true.mp allLowRows_f r hr
  simp only [rowTest, incomingTest, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
  have hx := h₁.2
  have hy := h₂.1.2
  rw [translate] at hx hy
  have hp : 0 ≤ 3+φ := by decide +kernel
  simp only [coeff, assignedCoeff, hlook]
  rw [← heq, translate]
  exact incomingLine _ _ _ _ _ _ _ (by decide +kernel) hc.2.2.1
    (inputOrder _ _ _ _ _ hu (Rat.le_of_lt hu') hp)
    (inputOrder _ _ _ _ _ hz hl hp) hx hy

private theorem subtractBonus (a b g y x k l : Rat)
    (h : l ≤ g/2*(a*y-b*x)) :
    g*(k+b*x)/2+l ≤ g*(k+a*y)/2 := by grind

private theorem actualHead (z j k a : Rat) (hu : z ≤ k) (hju : j < 0.24)
    (ha : 0 ≤ 1-k+0.37-a*0.24) (hp : 0 ≤ a) :
    0 ≤ 1-z+0.37-a*j := by
  have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hju) hp
  grind

private theorem activeHead (z j : Rat) (hu : z ≤ κ) (hju : j < 0.24) :
    0 ≤ 1-z+0.37-(3+φ)*j :=
  actualHead z j κ (3+φ) hu hju (by decide +kernel) (by decide +kernel)

theorem tailZero (j : Rat) (hj : 0.24 ≤ j) :
    coeff j = 0 ∧ assignedCoeff j = 0 := by
  have hhi : ∀ r ∈ headRows, r.hi ≤ 0.24 := by
    have hh : headRows.all (fun r => decide (r.hi ≤ 0.24)) = true := by decide +kernel
    simpa only [List.all_eq_true, decide_eq_true_eq] using hh
  have hnone : headRows.find? (fun r => decide (j < r.hi)) = none := by
    apply List.find?_eq_none.mpr
    intro r hr
    have := hhi r hr
    simp [show ¬j < r.hi by grind]
  simp [coeff, assignedCoeff, lookup, hnone]

/-- Restate the two-incoming-direction check directly in terms of the
    two head bonuses, including all excesses at or above 0.240. -/
theorem bonusUpgrade (z j : Rat) (hz : f ≤ z) (hu : z ≤ κ) (hj : 0 ≤ j) :
    bonus (assignedCoeff j) j (1-z) + liftAmount j ≤
      bonus (coeff j) j (1-z+0.37) := by
  by_cases h : j < 0.24
  · have hprice := Rat.le_of_lt (incomingUpgrade z j hz hu hj h)
    unfold bonus
    rw [pos (activeHead z j hu h)]
    exact subtractBonus _ _ _ _ _ _ _ hprice
  · obtain ⟨h₁,h₂⟩ := tailZero j (by grind)
    have hl : liftAmount j = 0 := by unfold liftAmount; grind
    rw [h₁, h₂, hl, Rat.add_zero]
    simp only [bonus, Rat.zero_mul]
    exact Rat.le_refl

/-! ## The full low-rate scalar comparison -/

/-- The common growth term pays the extra credit above the two cutoffs.
    The secondary cutoff also covers the first component fee. -/
theorem extraCredit (z : Rat) :
    (z₁ ≤ z → 0.125 < 35.5*(z-f)) ∧
    (z₂ ≤ z → 0.125+fee < 35.5*(z-f)) := by
  have hfee : fee = 0.073 := rfl
  unfold z₁ z₂
  grind

/-- All the scalar low-site targets, including two distinct excesses with
    independent assignment status and the two-incoming-direction comparison. -/
theorem lowSite (z : Rat) (hz : f ≤ z) (hu : z ≤ κ) :
    (∀ j, 0 ≤ j → j ≤ y → bounds z j) ∧
    (∀ a b j k, 0 ≤ j → j ≤ y → 0 ≤ k → k ≤ y →
      0.00951+35.5*(z-f) < Dlow z (j+k)+member a z j+member b z k) ∧
    (∀ j, 0 ≤ j → j < 0.24 →
      liftAmount j < γ/2*(coeff j * (1-z+0.37-(3+φ)*j) -
        assignedCoeff j * posPart (1-z-(3+φ)*j))) :=
  ⟨fun j => lowPrices z j hz hu, fun a b j k => mixedMembers a b z j k hz hu,
    fun j => incomingUpgrade z j hz hu⟩

end Reservations.Sites.Low
