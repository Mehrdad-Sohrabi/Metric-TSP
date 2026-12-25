import Reservations.CloudKruskalFloor
import Reservations.PathRows

/-! # Omitted premiums pay all cycle-rank referrals above the base count -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}
open Paths.Search
variable {r z : Label q.final.card}
open Paths.Polygon.Problem (ρ rho_nn)
variable {Q : Book q.F q.U} {S : Labels q.final.card}

def baseCount (q : Schedule R R.children) (H : Labels q.final.card) (J : Finset (Piece n)) : ℝ :=
  2*(q.spare H J:ℝ) + 4*(((q.heavyClasses H J).card:ℝ)-1)

namespace RimPairs
variable (b : q.RimPairs Q J H)
include b

theorem funded (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    {K : Piece n → Labels q.final.card} {E : Finset (Piece n)}
    (hE : E ⊆ J) (bound : E.card ≤ 2*((q.heavyClasses H J).card-1))
    (cover : S ⊆ J.biUnion K) (sub : ∀ V ∈ J, K V ⊆ q.linksAt H V)
    (count : ∀ V ∈ J, (K V).card + (if V ∈ q.terminals J \ q.isolates J then 2 else 0) ≤
      (if V ∈ E then 2 else 0) + (if V ∈ q.terminals J then 2*q.valence H V else 0))
    (total : (∑ V ∈ q.terminals J, q.valence H V) + 2*(q.isolates J).card +
      2*(q.heavyClasses H J).card = 2*(q.terminals J).card + q.cycles J) :
    (Column.f:ℝ)*(∑ e ∈ S, q.cycleRate Q J e) ≤
      ρ*(Column.f:ℝ)*q.baseCount H J + ∑ p ∈ q.heavyPool J \ H, Q.available x p := by
  let D := q.terminals J \ q.isolates J
  have rates := b.charge hx hq hh.sub (D:=D)
    (sdiff_subset.trans (q.terminal_sub J)) hE cover sub count
  have hD : (D.card:ℝ) + (q.isolates J).card = (q.terminals J).card := by
    exact_mod_cast (card_sdiff_add_card_eq_card
      (show q.isolates J ⊆ q.terminals J from filter_subset _ _))
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) total
  have h₂ := (Nat.cast_le (α:=ℝ)).mpr bound
  rw [Nat.cast_mul,Nat.cast_sub (q.classes_positive hj.2.1 H),Nat.cast_one,Nat.cast_ofNat] at h₂
  push_cast at h₁
  have omitted : (q.poolOmitted H J).card = q.cycles J := by
    exact Nat.add_right_cancel ((card_sdiff_add_card_eq_card hh.sub).trans (q.cycles_eq hj hh).symm)
  rw [omitted] at rates
  have h₃ : (∑ e ∈ S, q.cycleRate Q J e) ≤
      ρ*q.baseCount H J + 2*(∑ p ∈ q.poolOmitted H J, Q.average x p) := by
    rw [baseCount,spare]
    push_cast
    linarith only [rates,congrArg (fun r : ℝ => 2*ρ*r) h₁,congrArg (fun r : ℝ => 2*ρ*r) hD,
      mul_le_mul_of_nonneg_left h₂ rho_nn]
  have h₄ : 2*(Column.f:ℝ)*(∑ p ∈ q.poolOmitted H J, Q.average x p) ≤
      ∑ p ∈ q.heavyPool J \ H, Q.available x p := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have he := (mem_inter.mp (mem_sdiff.mp hp).1).1
    exact Q.two_f_available hx (mem_filter.mp he).1
      (q.prescribed_bound hx hq _ (mem_union_left _ he))
  have hf : 0 ≤ (Column.f:ℝ) := Incidence.paperPolicy.nonneg
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ hf]

end RimPairs
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.RimPairs.funded
