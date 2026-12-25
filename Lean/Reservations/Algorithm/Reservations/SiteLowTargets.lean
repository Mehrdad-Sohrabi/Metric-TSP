import Reservations.Low
import Reservations.SiteIncrements

/-! # Required low-site credits, §12 (pair:proof)
The smaller member is always selected. With two selected members the
credits below are the two member entries plus the mean of the last column.
With just one selected member the two specified mixed intervals have
different upper endpoints.
-/
namespace Reservations.Sites.Low

set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

def isMixed (a : Bool) (e : ℚ) : Bool :=
  if a then decide (e ≤ yPlus) else decide (e ≤ y+0.025)

def memberCredit (a : Bool) (z j : ℚ) : ℚ :=
  if a then Pa z + bonus (assignedCoeff j) j (1-z) + assigned j/2
  else γ*(1-z)/2 + g₀ + bonus (coeff j) j (1-z-θ+η₀) + needy j/2

def partnerPrice (a : Bool) (e : ℚ) : ℚ :=
  if e ≤ y then Ss*e else if isMixed a e then mixed e else Sh*e

def needCredit (z j e : ℚ) : ℚ :=
  γ*(1-z)/2 + bonus (coeff j) j (1-z) + min 0.084 (γ*(j+e)/2)
    + min G (G₂credit + Pb z e) + (if isMixed false e then γ/5 else 0)

def assignCredit (z j e : ℚ) : ℚ :=
  Pa z + bonus (assignedCoeff j) j (1-z) + 0.005 + min 0.120 (γ*(j+e)/2)
    + other (isMixed true e) z j e

def required (a b : Bool) (z j e : ℚ) :=
  if e ≤ y then memberCredit a z j + memberCredit b z e
  else if a then assignCredit z j e else needCredit z j e

def slack (a : Bool) (z e : ℚ) :=
  (if e ≤ y then 0.00951 else
    if a then (if isMixed true e then 0.000988 else 0.000000200)
    else (if isMixed false e then 0.001039 else 0.000171)) + 35.5*(z-f)

theorem memberCredit_net (a : Bool) (z j : ℚ) :
    member a z j = memberCredit a z j - Ss*j := by
  cases a <;> simp only [member,memberCredit,Bool.false_eq_true,ite_true,ite_false] <;> ring

/-- Scalar comparison at arbitrary rational data in the range of an
actual low site, including the smaller credits at jumps. -/
theorem target_price (a b : Bool) {z j e : ℚ} (hz : f ≤ z) (hu : z < κ)
    (hj : 0 ≤ j) (hs : j ≤ y) (he : j ≤ e) (ha : e ≤ aH) :
    slack a z e + Ss*j + partnerPrice a e < Dlow z (j+e) + required a b z j e := by
  by_cases h : e ≤ y
  · have hm := mixedMembers a b z j e hz hu.le hj hs (hj.trans he) h
    rw [memberCredit_net,memberCredit_net] at hm
    rw [slack,partnerPrice,required,ite_eq_left h,ite_eq_left h,ite_eq_left h]
    linarith only [hm]
  have H := lowPrices z j hz hu.le hj hs
  have he' : y ≤ e := le_of_not_ge h
  rw [slack,partnerPrice,required,ite_eq_right h,ite_eq_right h,ite_eq_right h]
  cases a
  · by_cases hm : e ≤ y+0.025
    · have hh := H.2.2.1 e he' hm
      simp only [oneNeedy,needCredit,isMixed,decide_eq_true hm,Bool.false_eq_true,
        ite_true,ite_false] at hh ⊢
      linarith only [hh]
    · have hh := H.2.2.2.1 e (le_of_not_ge hm) ha
      simp only [oneNeedy,needCredit,isMixed,decide_eq_false hm,Bool.false_eq_true,
        ite_true,ite_false] at hh ⊢
      linarith only [hh]
  · by_cases hm : e ≤ yPlus
    · have hh := H.2.2.2.2.1 e he' hm
      simp only [oneAssigned,assignCredit,other,isMixed,decide_eq_true hm,Bool.false_eq_true,
        ite_true,ite_false] at hh ⊢
      linarith only [hh]
    · have hh := H.2.2.2.2.2 e (le_of_not_ge hm) ha
      simp only [oneAssigned,assignCredit,other,isMixed,decide_eq_false hm,Bool.false_eq_true,
        ite_true,ite_false] at hh ⊢
      linarith only [hh]

end Reservations.Sites.Low
