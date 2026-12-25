import Reservations.SoftNextEnvelopeTight

/-! # Uniform bounds on the support still needed for the comparison -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}

theorem LiveData.dimension_limits {p t m k z F b s L Q : ℕ} (D : LiveData t m p k z F b s L Q)
    (hi : 2 ≤ p) (bound : F+s ≤ z+2*(t-p-2*k)+4*(k-1)+2*p)
    (height : HeightTest t m p k z F L Q) :
    HeightEnvelope p (t-p-2*k) (k-1) z s F ∧ t ≤ 5*p ∧ z ≤ 3*p ∧ F+s ≤ 9*p := by
  have hk := D.hk
  have ht := D.ht
  have max := D.marks
  have dims : (t-p-2*k)+p+2*(k-1)+2=t := by omega
  have env := envelope_test (m:=m) hi (by rw [dims];exact max) bound
    D.support D.charged D.large height
  obtain ⟨hz,ht',hf⟩ := env.sharp
  rw [dims] at ht'
  exact ⟨env,ht',hz,hf⟩

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem dimensions_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (h : 0 < P.localGap A G J) :
    let p := (q.isolates J).card
    let t := (q.terminals J).card
    let k := (q.heavyClasses (B.heavy J) J).card
    HeightEnvelope p (t-p-2*k) (k-1) (q.cycles J) (P.terminalCount J) (P.failures J) ∧
      t ≤ 5*p ∧ q.cycles J ≤ 3*p ∧ P.failures J + P.terminalCount J ≤ 9*p := by
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have rel := r.prior.shape.support.shape.focused.rel
  have three := r.prior.shape.support.shape.focused.pending.2.1
  have multi := P.many_isolates_of_pos A G hx hq hs hf hsat hp hj h
  have data := r.data
  unfold liveData at data
  exact data.dimension_limits multi (P.direct_joint A hx hq rel (card_pos.mp (by omega)))
    (P.height_of_pos A G hx hq hs hf hsat rel three h)

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.dimensions_of_pos
