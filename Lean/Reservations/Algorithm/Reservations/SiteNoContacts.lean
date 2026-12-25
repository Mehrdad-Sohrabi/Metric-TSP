import Reservations.SiteSpokeNet
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Endpoints with no prescribed outgoing portion (§12)

Medium sites have no request at the larger endpoint. High sites with
two small members have no requests. The remaining liability there is
only the restoration still charged to a member with no outgoing pool.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests
set_option maxHeartbeats 2250000
set_option maxRecDepth 6400
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}

namespace SiteRequests.Selection
variable {Z : SiteRequests L} (H : Z.Selection)

theorem outgoing_zero (i : Fin L.m) (U : Piece (n+1))
    (h0 : Z.pool i U = 0) (hw : Z.witness i = 0) : H.outgoing i U = 0 := by
  refine sum_eq_zero fun j hj => ?_
  have hh := H.ordinary_unique i U hj
  change (match j.val with | some u => Z.pool i u | none => Z.witness i) = 0
  rcases hh with h|h <;> rw [h] <;> assumption

end SiteRequests.Selection

local notation "𝒵" => fundedRequests L p q t l w

theorem smaller_ne_larger (L : D.Schedules hx) (i : Fin L.m) :
    smallerEnd L i ≠ largerEnd L i := by
  rw [smallerEnd,largerEnd]
  split
  · exact (L.avail i).adj.ne
  exact (L.avail i).adj.ne.symm

theorem outside_witness_zero (hw : WitnessDirections L w) {i : Fin L.m}
    (hn : ¬ highSingle L i) : w i = 0 := (hw i).2 fun h => hn h.1.1

theorem medium_unassigned (H : (𝒵).Selection) (hw : WitnessDirections L w)
    {i : Fin L.m} (hi : isMedium L i) :
    H.outgoing i (largerEnd L i) = 0 ∧ ∀ U, (𝒵).incoming i U = 0 := by
  have hh : ¬ highSingle L i := fun h => hi.2.not_ge h.1
  have hn := (smaller_ne_larger L i).symm
  refine ⟨H.outgoing_zero _ _ ?_ (outside_witness_zero hw hh),fun U => ?_⟩
  · simp [fundedRequests,withLargePool,allContactPool,contactPool,hh,hi.1.not_gt,hn]
  simp [incoming,hi.1.not_gt,hh]

theorem high_two_unassigned (H : (𝒵).Selection) (hp : MediumDirections L p)
    (hw : WitnessDirections L w) {i : Fin L.m} (hz : (fH:ℝ) ≤ (L.trial i).z)
    (hy : largeEx L i ≤ (y:ℝ)) (U : Piece (n+1)) :
    H.outgoing i U = 0 ∧ (𝒵).incoming i U = 0 := by
  have hh : ¬ highSingle L i := fun h => hy.not_gt h.2
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hz
  have h0 := hp.1 i (fun h => hz.not_gt h.2)
  refine ⟨H.outgoing_zero _ _ ?_ (outside_witness_zero hw hh),?_⟩
  · simp [fundedRequests,withLargePool,allContactPool,contactPool,hh,hk.not_gt,h0]
  simp [incoming,hk.not_gt,hh]

theorem medium_residual (L : D.Schedules hx) (rx : RationalData x) (p : Fin L.m → ℝ)
    (q : Fin L.m → Piece (n+1) → ℝ) (t l w : Fin L.m → ℝ)
    {i : Fin L.m} (hi : isMedium L i) :
    rootNetRemainder L rx p q t l w i ≤ largeRefund L i - componentFees L i := by
  rw [rootNetRemainder,ite_eq_right hi.1.not_gt,ite_eq_left hi.2,restoration_split]
  linarith only [(small_refund_cap L i).1]

theorem high_two_residual (L : D.Schedules hx) (rx : RationalData x) (p : Fin L.m → ℝ)
    (q : Fin L.m → Piece (n+1) → ℝ) (t l w : Fin L.m → ℝ)
    {i : Fin L.m} (hz : (fH:ℝ) ≤ (L.trial i).z) (hy : largeEx L i ≤ (y:ℝ)) :
    rootNetRemainder L rx p q t l w i = smallRefund L i + largeRefund L i := by
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hz
  rw [rootNetRemainder,ite_eq_right hk.not_gt,ite_eq_right hz.not_gt,
    ite_eq_right hy.not_gt,restoration_split]

theorem upper_no_larger (H : (𝒵).Selection) (hl : LargeDirections L rx l)
    (hw : WitnessDirections L w) {i : Fin L.m} (hi : highSingle L i)
    (hz : 0.61 ≤ (L.trial i).z) (hc : (L.step i).increase (L.site i) ≠ 1) :
    H.outgoing i (largerEnd L i) = 0 := by
  have hn : ¬ usesLarge L rx i := fun h =>
    Bool.false_ne_true ((lower_false L rx i hz).symm.trans h.2.1)
  have h0 := (hl i).2 hn
  have h1 := (hw i).2 fun h => hc h.2.2.1
  exact H.outgoing_zero _ _ ((high_small_pool p q t l w hi).2.1.trans h0) h1

end Reservations.Assembly
