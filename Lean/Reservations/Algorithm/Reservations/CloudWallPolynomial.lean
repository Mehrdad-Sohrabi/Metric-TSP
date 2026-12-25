import Reservations.CloudWallRaised
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! An explicit lower bound for the strengthened second witness price. The loss term uses the same shore as the exterior quotient. -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Mid
open Real HeadPole Laminar.HeadTripod.Middle
set_option maxHeartbeats 3200000
set_option maxRecDepth 6400

private def start (e : ℝ) :=
  3.41040 * U e * (0.303*(1-e/2) + 0.0335*(1-e)/2) * (0.992-e/2) * (1-e)

private theorem at_start {e : ℝ} (he : 0.282 ≤ e) (hi : e ≤ 0.4) :
    D e - 0.0233 + 0.137*(e-0.282) + (e-0.282)^2 ≤ start e := by
  let y := e-0.282
  have y0 : 0 ≤ y := sub_nonneg.mpr he
  have y1 : y ≤ 0.118 := by unfold y; linarith only [hi]
  have eq : start e - D e =
      -29115638420845429/1250000000000000000 + 42817631590309/312500000000000*y +
      y^2*(576545346783/500000000000 - 213222471/312500000*y) +
      2868999/20000000*y^4 := by unfold start U D y; ring
  have v := mul_le_mul_of_nonneg_left
    (show 1 ≤ 576545346783/500000000000 - 213222471/312500000*y by linarith only [y1])
    (sq_nonneg y)
  change D e - 0.0233 + 0.137*y + y^2 ≤ start e
  linarith only [eq,v,y0,sq_nonneg (y^2)]

private def plainPrice (e t z d : ℝ) :=
  t + 3.41040 * ((1-e/2)*base t z*(box e z*(V e-z+d)+z*(0.5-t-e+d)) +
    (1-e)*box e z*(0.5-t-e+d)*0.0335) * (0.5-t+z-e/2)

private theorem plain_le_raised {e t z d : ℝ} (hi : e ≤ 0.4) (hz : 0 ≤ z)
    (ht : z ≤ t) (hu : t ≤ 0.287) : plainPrice e t z d ≤ raisedPrice e t z d := by
  have q : 0 ≤ 0.5-t+z-e/2 := by linarith only [hi,hz,hu]
  have q₁ : 0 ≤ 1-e := by linarith only [hi]
  have q₂ : 0 ≤ 1-e/2 := by linarith only [hi]
  have q₃ : 0 ≤ base t z := by unfold base; linarith only [hz,hu]
  have q₄ : 0 ≤ box e z := by unfold box; linarith only [hi,ht,hu]
  have q₅ : 0.5-t-e+d ≤ raisedFloor e t d := le_max_right _ _
  unfold plainPrice raisedPrice raisedWeight
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) q)
  gcongr

theorem raised_lower {e t z d : ℝ} (he : 0.282 ≤ e) (hi : e ≤ 0.4) (hz : 0 ≤ z)
    (ht : z ≤ t) (hu : t ≤ 0.287) (hd : d ≤ e/2) :
    D e - 0.0233 + 0.137*(e-0.282) + (e-0.282)^2 + 0.578*z +
      0.02*(t-z) - 0.297*(e/2-d) ≤ raisedPrice e t z d := by
  let A := 0.5-t+z-e/2
  let B := 0.992-e/2
  let H := 1-e/2
  let C := 1-e
  let X := (B-z)*(C-z)+z*(U e-z)
  let g := 1-1.5*(t-z)
  have a0 : 0 ≤ A := by unfold A; linarith only [hi,hz,hu]
  have a1 : A ≤ 0.359 := by unfold A; linarith only [ht,he]
  have b0 : 0 ≤ B-z := by unfold B; linarith only [hi,ht,hu]
  have b1 : B ≤ 0.851 := by unfold B; linarith only [he]
  have h0 : 0 ≤ H := by unfold H; linarith only [hi]
  have h1 : H ≤ 0.859 := by unfold H; linarith only [he]
  have c0 : 0 ≤ C-z := by unfold C; linarith only [hi,ht,hu]
  have c1 : C ≤ 0.718 := by unfold C; linarith only [he]
  have g0 : 0 ≤ g := by unfold g; linarith only [hz,hu]
  have g1 : g ≤ 1 := by unfold g; linarith only [ht]
  have u0 : 0 ≤ U e-z := by unfold U; linarith only [hi,hu,ht]
  have u1 : U e ≤ 0.359 := by unfold U; linarith only [he]
  have b2 : 0 ≤ B := by linarith only [b0,hz]
  have u2 : 0 ≤ U e := by linarith only [u0,hz]
  have c2 : 0 ≤ C := by linarith only [c0,hz]
  have z1 := ht.trans hu
  have x0 : 0 ≤ X := add_nonneg (mul_nonneg b0 c0) (mul_nonneg hz u0)
  have x1 : X ≤ 0.851*0.718 := by
    refine le_trans (b:=B*C) ?_ (mul_le_mul b1 c1 c2 (by norm_num))
    unfold X
    have s : 0 ≤ B+C-U e := by unfold B C U; linarith only [hi]
    linarith only [mul_nonneg s hz]
  have b3 : B-z ≤ 0.851 := by linarith only [b1,hz]
  have u3 : U e-z ≤ 0.359 := by linarith only [u1,hz]
  let p := 3.41040 * U e * (0.303*H+0.0335*C)*(B+U e)
  let q := 3.41040 * (0.303*H*(X+1.5*A*X+A*g*z) + 0.0335*C*(B-z)*(U e-z+A))
  let r := 3.41040 * A * (0.303*H*g*B + 0.0335*C*(B-z))
  have hp : p ≤ 0.422 := by
    unfold p
    refine le_trans (b:=3.41040*0.359*(0.303*0.859+0.0335*0.718)*(0.851+0.359)) ?_ (by norm_num)
    gcongr
  have hq : q ≤ 0.98 := by
    unfold q
    refine le_trans (b:=3.41040*(0.303*0.859*(0.851*0.718+1.5*0.359*(0.851*0.718)+
      0.359*1*0.287)+0.0335*0.718*0.851*(0.359+0.359))) ?_ (by norm_num)
    gcongr
  have hr : r ≤ 0.297 := by
    unfold r
    refine le_trans (b:=3.41040*0.359*(0.303*0.859*1*0.851+0.0335*0.718*0.851)) ?_ (by norm_num)
    gcongr
  have eq : plainPrice e t z d = start e + z - p*z + 3.41040*0.0335*C*U e*z^2 +
      (t-z) - q*(t-z) - r*(e/2-d) := by
    unfold plainPrice start p q r base box V X A H B C U g
    ring
  refine le_trans ?_ (plain_le_raised hi hz ht hu)
  linarith only [eq,at_start he hi,mul_nonneg (mul_nonneg c2 u2) (sq_nonneg z),
    mul_le_mul_of_nonneg_right hp hz,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hd)]

end Reservations.Exterior.Proposals.Small.Mid
#print axioms Reservations.Exterior.Proposals.Small.Mid.raised_lower
