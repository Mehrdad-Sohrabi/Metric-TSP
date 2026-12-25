import Reservations.PathAdvanceHeight

/-!
# A uniform deduction for a block with more than two non-isolate terminals

In these blocks a positive charge requires a failed edge with both
ends ordinary, even if there are marks. Retain the direct price and
use the dense count instead of charging every failure to an isolate.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

theorem offpath_integer {p a u z F b s L Q : ℕ}
    (hp : 2 ≤ p) (big : 0 < a+u)
    (dense : F ≤ z+2*(a+u+1)+b) (charged : Q ≤ L) (large : Q ≤ 2*a)
    (support : L ≤ a+s) (rank : L ≤ a+u+1) (zero : z = 0 → L = 0)
    {e : ℕ} (special : e = 0 ∨ (e = 730-214*p ∧
      (p=2 → a≠1) ∧ F+s ≤ z+a+4*u+2*p)) :
    209*F+365*a+151*u+e+96*Q+44*L+8 ≤
      160*p+1160*a+1204*u+218*z+209*b := by
  by_contra! high
  have bound : 160*p + 237*a + 495*u + 9*z < 566+e := by
    clear hp big large support zero special
    omega
  rcases special with rfl|⟨rfl,odd,all⟩
  · have ez : z = 0 := by omega
    have := zero ez
    omega
  by_cases many : 4 ≤ p
  · have small : 730-214*p = 0 := by omega
    omega
  have two : p = 2 := by omega
  by_cases extra : 0 < u
  · have : a = 0 := by omega
    omega
  by_cases none : s = 0 <;> omega

theorem offpath_price {t m p k z F b s L Q : ℕ} {g : ℝ}
    (D : LiveData t m p k z F b s L Q) (hp : 2 ≤ p) (big : t ≠ p + 2)
    (odd : t % 2 = 1 → m < t) (zero : z = 0 → L = 0)
    (all : m = t → F + (t-p) + s ≤ z+2*(t-p-2*k+k)+4*(k-1)+2*p)
    (mid : g + 0.160*(p:ℝ)+1.160*((t:ℝ)-p-2*k)+1.204*((k:ℝ)-1)+0.218*(z:ℝ) ≤
      0.209*(F:ℝ)+(Column.ell:ℝ)*jointFee t m p k+0.096*(Q:ℝ)+0.044*(L:ℝ)) :
    g + 0.008 ≤ 0.209*(b:ℝ) := by
  have ht := D.ht
  have hk := D.hk
  have cnt := offpath_integer (a:=t-p-2*k) (u:=k-1) (F:=F) (b:=b) (s:=s)
    (e:=specialFee t m p) hp (by omega) (by have := D.dense; omega)
    D.charged D.large D.support (by have := D.rank; omega) zero (by
      unfold specialFee
      split
      next full =>
        have hh := all full
        refine .inr ⟨rfl,?_,by omega⟩
        intro pair ha
        have := odd (by omega)
        omega
      exact .inl rfl)
  have amt : 209*(F:ℝ)+365*(↑(t-p-2*k:ℕ):ℝ)+151*(↑(k-1:ℕ):ℝ)+
      (specialFee t m p:ℝ)+96*Q+44*L+8 ≤
      160*(p:ℝ)+1160*(↑(t-p-2*k:ℕ):ℝ)+1204*(↑(k-1:ℕ):ℝ)+218*z+209*b :=
    by exact_mod_cast cnt
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub hk] at amt
  push_cast at amt
  linarith only [mid,amt,fee_special hk hp ht D.marks]

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem inner_price (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J)
    (ne : (q.terminals J).card ≠ (q.isolates J).card + 2) :
    P.localGap A G J + 0.008 ≤ 0.209*(P.innerFailures J:ℝ) := by
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.prior.shape.support.shape.focused.rel
  have hd := r.data
  unfold liveData at hd
  have multi := P.many_isolates_of_pos A G hx hq hs hf hsat hp hj h
  have hb := (mem_filter.mp hj).1
  have hn := P.xp_nn A G hx hq hf hb
  have he := q.bridgeCreditAt_nn hx hj
  have marks := joint_integral hx hq hr (B.basis _ hb) (B.best _ hb)
  have ha : (q.spare (B.heavy J) J:ℝ) =
      (q.terminals J).card - ((q.isolates J).card:ℝ)-2*(q.heavyClasses (B.heavy J) J).card := by
    unfold spare
    push_cast
    rfl
  have rates : qE ≤ (Paths.Price.w₀:ℝ) ∧ 0.262 ≤ 2*qE ∧
      qE*(2*(Column.f:ℝ)) ≤ 0.044 := by
    norm_num [Paths.Price.w₀,Column.k,Column.ded,qE,Paths.Price.qE,Paths.Price.τ,
      Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,Column.h,Column.fH,
      Column.theta,Column.R,Column.f]
  have ht := hd.ht
  have hk := hd.hk
  have hh := P.live_funding A G hx hq hs hsat hr (by omega) HeavyDirections.middleRate
    (rates.1.trans weight_limits.2.1)
  rw [liveCredit,max_eq_right (sub_nonpos.mpr rates.1),zero_mul,sub_zero,ha] at hh
  have ho := P.order.priority hx hq J hb
  have hc := mul_le_mul_of_nonneg_left ((q.circuit J).live_pressure hr ho)
    HeavyDirections.middleRate.weight_nn
  have mid : P.localGap A G J + 0.160*((q.isolates J).card:ℝ) +
      1.160*(((q.terminals J).card:ℝ) - (q.isolates J).card -
        2*(q.heavyClasses (B.heavy J) J).card) +
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1)+0.218*(q.cycles J:ℝ) ≤
      0.209*(P.failures J:ℝ)+(Column.ell:ℝ)*jointFee (q.terminals J).card (q.marked J).card
        (q.isolates J).card (q.heavyClasses (B.heavy J) J).card+
      0.096*(chargedCount B J:ℝ)+0.044*(liveCount B J:ℝ) := by
    rw [localGap,ite_eq_left hr.2]
    unfold BlockTrees.completionCap at hh
    unfold liveCount at *
    linarith only [hn,he,marks,hh,hc,
      mul_le_mul_of_nonneg_right rates.2.1 (Nat.cast_nonneg (α:=ℝ) (q.cycles J)),
      mul_le_mul_of_nonneg_right rates.2.2
        (add_nonneg (Nat.cast_nonneg (α:=ℝ) ((q.circuit J).liveStrings (B.heavy J)).card)
          (Nat.cast_nonneg (α:=ℝ) (q.cycles J)))]
  refine offpath_price hd multi ne (q.odd_mark_bound hb)
    (fun hz => (q.circuit J).live_zero hr (B.basis _ hb) hz) ?_ mid
  intro full
  have eq := eq_of_subset_of_card_le (q.mark_terminal_base J) full.ge
  exact P.all_terminal_joint A hx hq hr (fun U ht =>
    .inl (mem_filter.mp (show U ∈ q.marked J from eq.symm ▸ ht)).2.2.2.1.ge)

theorem offpath_inner (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J)
    (ne : (q.terminals J).card ≠ (q.isolates J).card + 2) :
    1 ≤ P.innerFailures J ∧ 1 ≤ (q.innerBridges J).card := by
  have bound := P.inner_price A G hx hq hs hf hsat hp hj h ne
  have pos : 0 < (P.innerFailures J:ℝ) := by linarith only [h,bound]
  have hi : 0 < P.innerFailures J := by exact_mod_cast pos
  exact ⟨hi,hi.trans_le (P.inner_le_bridges A hj)⟩

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.inner_price
