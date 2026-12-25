import Reservations.SiteLowJoint

/-! # Recover the two-needy tariff at a selected low step

Both single-member tests use 0.01486. Their midpoint still earns
this amount when the two excesses differ. -/
namespace Reservations.Sites.Low
set_option maxHeartbeats 1200000
set_option maxRecDepth 6400

theorem needy_column (z j : Rat) (hz : f ≤ z) (hu : z ≤ κ) (hj : 0 ≤ j) (hs : j ≤ y) :
    0.01486 + 35.5*(z-f) < Dlow z (2*j) + 2*member false z j := by
  have h := (lowPrices z j hz hu hj hs).1
  simp only [member,twoNeedy,Bool.false_eq_true,ite_false] at h ⊢
  linarith only [h]

theorem needy_margin {z j e : ℚ} (hz : f ≤ z) (hu : z < κ)
    (hj : 0 ≤ j) (hs : j ≤ y) (he : j ≤ e) (ha : e ≤ y) :
    0.00535 + slack false z e + (Ss*j + partnerPrice false e) ≤
      Dlow z (j+e) + required false false z j e := by
  have a := needy_column z j hz hu.le hj hs
  have b := needy_column z e hz hu.le (hj.trans he) ha
  rw [memberCredit_net] at a b
  rw [slack,partnerPrice,required,ite_eq_left ha,ite_eq_left ha,ite_eq_left ha]
  linarith only [a,b,midpointPrice z j e hz hu.le hs ha]

end Reservations.Sites.Low

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x} {i : Fin L.m}
  {q : Fin L.m → Piece (n+1) → ℝ}

theorem low_row_needy (hq : LowDirections L rx q)
    (hz : (L.trial i).z < (k0:ℝ)) (hy : largeEx L i ≤ (y:ℝ))
    (hs : smallAssigned L i = false) (he : largeAssigned L i = false) :
    0.00535 + (siteCharge L L.sideCredit i + memberBill L i) ≤ lowRow L rx i (q i) := by
  have hl : exactLarge L rx i ≤ Sites.y := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactLarge_cast]
    exact hy
  obtain ⟨h1,h2,h3,h4,h5,_⟩ := low_domain L rx i hz
  have h := Grid.sc_le (Sites.Low.needy_margin h1 h2 h3 h4 h5 hl)
  have hinc := ((hq i).2 hz).2.2
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_add,
    show ((0.00535:ℚ):ℝ) = 0.00535 by norm_num] at h
  change 0.00535 + lowMargin L rx false i + lowMembers L rx false i ≤
    (Sites.Dlow (exactRate L rx i) (exactSmall L rx i + exactLarge L rx i):ℝ) +
      lowRequest L rx false false i at h
  rw [siteCharge,low_allowance L rx i hz,lowRow]
  rw [hs,he]
  linarith only [h,hinc]

end Reservations.Assembly
#print axioms Reservations.Assembly.low_row_needy
