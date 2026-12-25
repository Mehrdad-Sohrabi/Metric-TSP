import Reservations.SpokeAdvanceMarkerRates
import Reservations.SpokeAdvanceOrientPayment
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Weighted price bound for each positive layer of the remaining
third-contact sites. The factor of two is only paid on left tests. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 850000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
open Matching Spokes.PieceBudget RecursiveTSP.Price.Exposure
open Pivot (costly)
variable {E F : Labels (n+1)} {Z : Piece (n+1)}

variable {path : Fin L.m → Labels (n+1)} {Aset : Finset (Fin L.m)}
    {edge : Fin L.m → Label (n+1)}

namespace Rate
variable {p s t b w u gain m : ℝ}

theorem scale (pos : 0 ≤ b) (rate : u*m ≤ b*(s+t)) (hm : 0 < m)
    (hw : 0 ≤ w) (low : s*w ≤ p) (hi : p + t*w ≤ m*gain) : u*w ≤ b*gain := by
  apply le_of_mul_le_mul_left _ hm
  calc
    m*(u*w) = u*m*w := by ring
    _ ≤ b*(s+t)*w := mul_le_mul_of_nonneg_right rate hw
    _ = b*(s*w+t*w) := by ring
    _ ≤ b*(m*gain) := mul_le_mul_of_nonneg_left ((add_le_add low le_rfl).trans hi) pos
    _ = m*(b*gain) := by ring

end Rate
variable {pay : Fin L.m → ℝ}

theorem scaled (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (pr : ∀ i ∈ S, Mate.Tight W pay i) (obs : ∀ i ∈ S, Trace L i 0.025)
    (off : ∀ i ∈ S, ¬Orient.possible L i)
    (s b : ℝ) (pos : 0 ≤ b) (left : 8.94 ≤ b*(s+0.0491)) (right : 2.68 ≤ b*(s+0.0044))
    (low : ∀ i ∈ S, s * L.price i ≤ pay i) :
    (∑ i ∈ S, L.price i) ≤ b * tourRoom W := by
  obtain ⟨path,⟨R⟩⟩ := portfolio W hT obs
  have outside : R.Outside := by
    intro i hi own
    let Z := R.obs i hi
    exact off i hi (.inr ⟨_,Z.plain,Z.X,Z.Y,Z.ex,Z.ey,Z.apart,own⟩)
  obtain ⟨A,e,P,size,fit⟩ := R.oriented_pick hT full outside
  obtain ⟨F,_,avoid,gain⟩ := P.limited hT full fit hn hc unit
  let Q := P.selection
  have eq : (∑ i ∈ A, (units path S i:ℝ) * L.price i) =
      ∑ j, (units path S (Q.pick j):ℝ) * L.price (Q.pick j) := by
    change (∑ i ∈ Q.sites, (units path S i:ℝ) * L.price i) = _
    conv_lhs => rw [← Q.image]
    exact sum_image Q.reverse.injective.injOn
  refine size.trans (le_trans ?_ (mul_le_mul_of_nonneg_left gain pos))
  rw [eq,mul_sum]
  refine sum_le_sum fun j _ => ?_
  let i := Q.pick j
  have hs : i ∈ S := P.subset (Q.mem j)
  have rate : (units path S i:ℝ) ≤ 2 := by
    unfold units
    split <;> norm_num
  by_cases yes : i ∈ F
  · have ne : ¬ Exclusive path S i := fun solo => avoid j solo yes
    have single : (units path S i:ℝ) = 1 := by simp [units,ne]
    exact Rate.scale (u:=(units path S i:ℝ)) pos
      (show (units path S i:ℝ) * 2.68 ≤ b*(s+0.0044) by rwa [single,one_mul])
      (by norm_num) (sitePrice_nonneg L i) (low i hs) (P.reversed full hT pr hc F j yes)
  exact Rate.scale (u:=(units path S i:ℝ)) pos
    (show (units path S i:ℝ) * 4.47 ≤ b*(s+0.0491) by linarith only [rate,left])
    (by norm_num) (sitePrice_nonneg L i) (low i hs) (P.direct full hT pr hc F j yes)

end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.scaled
