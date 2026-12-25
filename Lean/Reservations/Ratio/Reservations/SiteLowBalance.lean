import Reservations.SiteLowRates
import Reservations.SiteLowTargets

/-! # The low-site price row, including the unused fixed credit (pair:payment)

Here the statuses can be either assigned or needy. The graph construction
selects them. The target deducts the actual increment and head costs only
once, with the residual σ(θ−b) kept separately from the rate allowance.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
set_option maxHeartbeats 1500000

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def unusedFixed (i : Fin L.m) := (Sites.σ:ℝ)*((theta:ℝ)-(L.trial i).b)

theorem unusedFixed_nonneg (i : Fin L.m) : 0 ≤ unusedFixed L i :=
  mul_nonneg (by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.σ))
    (sub_nonneg.mpr (L.valid i).2.2.1)

theorem low_allowance (i : Fin L.m) (hz : (L.trial i).z < (k0:ℝ)) :
    allowance L i =
      (Sites.Dlow (exactRate L rx i) (exactSmall L rx i + exactLarge L rx i):ℝ) +
      unusedFixed L i := by
  have hσ : (Sites.σ:ℝ) = (rho:ℝ)*b/t := by
    change ((b*rho/t:ℚ):ℝ) = _
    push_cast
    ring
  rw [allowance_eq_scAllow,Realized.lowAllowance,ite_eq_left hz,Sites.Dlow,
    Rat.cast_add,site_balance_cast,exactTotal_cast,Rat.cast_mul,Rat.cast_sub,Rat.cast_sub,
    Rat.cast_one,exactRate_cast,unusedFixed,hσ,show Sites.θ = theta from rfl]
  have h := show (L.trial i).x = 1-(L.trial i).z-(L.trial i).b by
    rw [Incidence.Trial.z]
    ring
  rw [h]
  ring

def lowRequest (a b : Bool) (i : Fin L.m) : ℝ :=
  Sites.Low.required a b (exactRate L rx i) (exactSmall L rx i) (exactLarge L rx i)

def lowMargin (a : Bool) (i : Fin L.m) : ℝ :=
  Sites.Low.slack a (exactRate L rx i) (exactLarge L rx i)

def lowMembers (a : Bool) (i : Fin L.m) : ℝ :=
  ((Sites.Ss*exactSmall L rx i + Sites.Low.partnerPrice a (exactLarge L rx i) : ℚ):ℝ)

/-- The net price to be supplied by the actual attachments and their
directional bonuses. The two membership flags refer to the smaller and
larger excesses, respectively. -/
def lowNet (credit : D.Region → Bands.Region.Step (n+1) → ℝ) (a b : Bool) (i : Fin L.m) :=
  lowRequest L rx a b i + (cQ:ℝ)*siteIncrement L i -
    siteY L credit i - unusedFixed L i - lowMargin L rx a i +
    (memberBill L i - lowMembers L rx a i)

theorem low_target (i : Fin L.m) (hz : (L.trial i).z < (k0:ℝ)) (a b : Bool) :
    lowMembers L rx a i + lowMargin L rx a i + unusedFixed L i <
      allowance L i + lowRequest L rx a b i := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := low_domain L rx i hz
  have h := Rat.cast_lt (K := ℝ) |>.mpr
    (Sites.Low.target_price a b h1 h2 h3 h4 h5 h6)
  rw [low_allowance L rx i hz]
  unfold lowMembers lowMargin lowRequest
  simp only [Rat.cast_add] at h ⊢
  linarith only [h]

theorem low_price (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (i : Fin L.m) (hz : (L.trial i).z < (k0:ℝ)) (a b : Bool) :
    siteCharge L credit i + memberBill L i < lowNet L rx credit a b i := by
  unfold siteCharge lowNet
  linarith only [low_target L rx i hz a b]

end Reservations.Assembly
