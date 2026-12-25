import Reservations.PathNextDivide

/-!
# §6.7. Completing all doubled owners simultaneously

The forest bound pays all paired deficits simultaneously. These owners
each leave more than one and a half single-owner remainders in the
unspent isolate allotment.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

variable {B : q.BlockTrees}
namespace MissBatch
variable (M : q.MissBatch H T J)

theorem double_total (hx : x ∈ subtourLP n) (hc : B.completionCap J < 1) :
    (∑ U ∈ M.doubles, M.due U) ≤ B.completionCap J := by
  let L := M.doubles.biUnion (q.stake H T J)
  have hu (W) (hw : W ∈ L) : ∃ U ∈ M.doubles, W ∈ q.stake H T J U := mem_biUnion.mp hw
  choose! p hp hm using hu
  have hs (U) (h : U ∈ M.doubles) := M.sub (M.double_sub h)
  have hi : L ⊆ q.isolates J := fun W hw => (mem_filter.mp (hm W hw)).1
  have hd : (M.doubles : Set (Piece n)).PairwiseDisjoint (q.stake H T J) :=
    fun U hu V hv ne => M.path.stake_disjoint (hs U hu) (hs V hv) ne
  have hb := star_forest hx M.path.g.rel.1 p (fun W h => hs _ (hp W h)) hi hc
  unfold L at hb
  rw [sum_biUnion hd] at hb
  refine le_trans (sum_le_sum ?_) hb
  intro U hU
  refine (M.double_mass hx hU).trans_eq (sum_congr rfl ?_)
  intro W hw
  have h : W ∈ L := mem_biUnion.mpr ⟨U,hU,hw⟩
  have eq : p W = U := by
    by_contra ne
    exact disjoint_left.mp (hd (hp _ h) hU ne) (hm W h) hw
  rw [eq]

theorem rate_constants :
    (1+Paths.Global.T)*(Column.f:ℝ) ≤ ((Column.R:ℝ)-1)+0.048 ∧
    Paths.Global.T*(2*(Column.f:ℝ)) ≤ ((Column.R:ℝ)-1)-0.076 ∧
    0.160 ≤ (Column.R:ℝ)-1 ∧ 0 ≤ Paths.Global.T := by
  norm_num [Paths.Global.T,Paths.Price.T,Column.R,Column.B,Column.f,Column.v,
    Column.zeta,Column.mu,Column.rho]

theorem double_rate (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.doubles) :
    M.rate U ≤ M.due U + (((Column.R:ℝ)-1)-0.076) := by
  rw [rate,add_mul,one_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (M.double_cap hx hq hu)
    rate_constants.2.2.2).trans rate_constants.2.1)

theorem single_rate (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.singles) :
    M.rate U ≤ ((Column.R:ℝ)-1)+0.048 :=
  (mul_le_mul_of_nonneg_left (M.single_cap hx hq hu) tariff_values.2.1).trans rate_constants.1

theorem rates (hx : x ∈ subtourLP n) (hq : q.Full) (hc : B.completionCap J < 1)
    (h : 48*M.singles.card + 160*M.owners.card ≤
      76*M.doubles.card + 160*(q.isolates J).card) :
    (∑ U ∈ M.owners, M.rate U) ≤
      ((q.isolates J).card:ℝ)*((Column.R:ℝ)-1) + B.completionCap J := by
  have hd := sum_le_sum (s:=M.doubles) fun _ hu => M.double_rate hx hq hu
  have hs := sum_le_sum (s:=M.singles) fun _ hu => M.single_rate hx hq hu
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hd
  rw [sum_const,nsmul_eq_mul] at hs
  have hp : (M.singles.card:ℝ)+M.doubles.card = M.owners.card := by exact_mod_cast M.parts
  have he : 48*(M.singles.card:ℝ)+160*M.owners.card ≤
      76*(M.doubles.card:ℝ)+160*(q.isolates J).card := by exact_mod_cast h
  have hi : (M.owners.card:ℝ) ≤ (q.isolates J).card := by exact_mod_cast M.count
  rw [← sum_sdiff M.single_sub,← doubles]
  linarith only [hd,hs,he,M.double_total hx hc,
    congrArg (fun y : ℝ => y*((Column.R:ℝ)-1)) hp,
    mul_le_mul_of_nonneg_left rate_constants.2.2.1 (sub_nonneg.mpr hi)]

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.rates
