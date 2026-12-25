import Reservations.PathTokenTotal
import Reservations.PathCarrierFlow

/-!
# Claim (path:token), exact regional excess

All unmarked ends are counted once. The excess leaving a region is
its incoming load plus twice the number of retained unmarked links,
less one for each carrier.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played.Tracking
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Route
set_option maxHeartbeats 3400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} {a : Played P W} (t : a.Tracking)

theorem crossing_total (R : d.Region) (E : Edges n) (h : ∀ e ∈ E, Internal R.children e) :
    crossings R.P E = 0 := by
  refine Route.quiet fun e he hc => ?_
  obtain ⟨U,hu,V,hv,_,h⟩ := h e he
  obtain ⟨i,hi,j,hj,rfl⟩ := (mem_filter.mp h).2
  have hp := (R.mem_children.mp hu).2 hi
  have hq := (R.mem_children.mp hv).2 hj
  simpa only [mem_cutEdges_pair,hp,hq,not_true_eq_false,and_false,false_and,or_self] using hc

def crosses (U : Piece n) : Edges n →+ ℕ where
  toFun := crossings U
  map_zero' := by simp [crossings]
  map_add' := Route.crossed U

theorem load_sum (U) : t.load U = ∑ S, crossings U (t.unmarked S) :=
  map_sum (crosses U) t.unmarked univ

theorem load_eq (R) :
    (∑ U ∈ R.children, t.load U) = t.load R.P + 2*(t.unmarked R).card := by
  simp_rw [t.load_sum]
  rw [sum_comm]
  have he (S) : (∑ U ∈ R.children, crossings U (t.unmarked S)) =
      crossings R.P (t.unmarked S) + if S = R then 2*(t.unmarked S).card else 0 :=
    edge_flow R (fun _ h => t.internal h)
  simp_rw [he]
  rw [sum_add_distrib]
  simp

theorem outflow_eq (R) :
    t.outflow R + (t.carriers R).card = (t.load R.P:ℝ) + 2*(t.unmarked R).card := by
  have h (U) : t.excessAt U + (if 0 < t.load U then (1:ℝ) else 0) = t.load U := by
    unfold excessAt
    split
    next hp => rw [Nat.cast_sub hp,Nat.cast_one,sub_add_cancel]
    next hp => simp [Nat.eq_zero_of_not_pos hp]
  have hs := sum_congr (s₁ := R.children) rfl (fun U _ => h U)
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,← Nat.cast_sum,t.load_eq,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hs
  exact hs

def nonblocked (R) := t.carriers R \ a.blocked R

theorem carrier_eq (R) : t.carried R + (t.nonblocked R).card = (t.carriers R).card := by
  rw [carried,inter_comm,nonblocked]
  exact_mod_cast card_inter_add_card_sdiff (t.carriers R) (a.blocked R)

theorem incoming_eq (R) :
    (t.load R.P:ℝ) = t.incoming R + if 0 < t.load R.P then (1:ℝ) else 0 := by
  unfold incoming excessAt
  split
  next hp => rw [Nat.cast_sub hp,Nat.cast_one,sub_add_cancel]
  next hp => simp [Nat.eq_zero_of_not_pos hp]

theorem carrier_one (R) (h : 0 < t.load R.P) : 1 ≤ ((t.carriers R).card:ℝ) := by
  suffices hs : (t.carriers R).Nonempty by exact_mod_cast card_pos.mpr hs
  by_contra hs
  have hz : (∑ U ∈ R.children, t.load U) = 0 := sum_eq_zero fun U hu =>
    Nat.eq_zero_of_not_pos fun hm => hs ⟨U,mem_filter.mpr ⟨hu,hm⟩⟩
  rw [t.load_eq] at hz
  omega

theorem local_first (R) (edit byEnds : ℝ)
    (count : ((t.unmarked R).card:ℝ) ≤ untracked (a := a) R + remaining (P := P) R + edit)
    (spare : ((t.unmarked R).card:ℝ) + (if 0 < t.load R.P then (1:ℝ) else 0) ≤
      (t.nonblocked R).card + byEnds) :
    t.carried R + t.outflow R ≤ t.incoming R + untracked (a := a) R +
      remaining (P := P) R + edit + byEnds := by
  linarith only [count,spare,t.outflow_eq R,t.carrier_eq R,t.incoming_eq R]

end Reservations.Grid.PriceFamily.Played.Tracking
