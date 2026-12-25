import Reservations.SoftNextClosed
import Reservations.SoftNextSingleData

/-! # The positive-gap test with one isolated terminal -/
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

theorem LiveData.one_limits {t m k z F b s L Q : ℕ}
    (D : LiveData t m 1 k z F b s L Q)
    (hpar : m=t → t%2=0)
    (hj : F+m+s ≤ z+2*(t-1-2*k+k)+4*(k-1)+3*1)
    (h : HeightTest t m 1 k z F L Q) :
    (t=4 ∧ k=1 ∨ (t=5 ∨ t=6) ∧ k=2) ∧ z≤3 ∧ 1≤m := by
  have hk := D.hk
  have ht := D.ht
  have h4 := D.four
  have hm : 1 ≤ m := by have := D.multiple; omega
  have dim : t-1-2*k+2*(k-1)+3=t := by omega
  have max : m ≤ t-1-2*k+2*(k-1)+3 := by rw [dim];exact D.marks
  have parity : m=t-1-2*k+2*(k-1)+3 → (t-1-2*k+2*(k-1)+3)%2=0 := by
    rw [dim];exact hpar
  have extra := D.extra
  have h' := single_height_limits (a:=t-1-2*k) (u:=k-1)
    (F:=F) (z:=z) (s:=s) hm max parity
    (by have := D.contact;omega)
    (by omega)
    (by have := D.dense;omega)
    (by omega) D.support D.charged D.large D.live (by have := D.rank;omega) (by
      have he := Nat.min_le_left m ((t-1-2*k)+(k-1)+(2+m-t))
      change shiftedMarks t m 1 k ≤ m at he
      have := D.trial
      omega) (by simpa only [HeightTest,Nat.mul_one] using h)
  omega

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem single_of_pos (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 1) (h : 0 < P.localGap A G J) :
    let t := (q.terminals J).card
    let k := (q.heavyClasses (B.heavy J) J).card
    (t=4 ∧ k=1 ∨ (t=5 ∨ t=6) ∧ k=2) ∧ q.cycles J≤3 ∧ 1≤(q.marked J).card := by
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have rel := r.prior.shape.support.shape.focused.rel
  have ht := r.prior.shape.support.shape.focused.pending.2.1
  have data := r.data
  have hgt := P.height_of_pos A G hx hq hs hf hsat rel ht h
  have joint := P.terminal_joint_simple A hx hq rel
  unfold liveData at data
  rw [hi] at hgt data joint
  apply data.one_limits _ joint hgt
  intro hm
  by_contra hodd
  have := q.odd_mark_bound (mem_filter.mp hj).1 (by omega)
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.single_of_pos

