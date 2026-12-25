import Reservations.PathFullCharges

/-!
# Section 6.3, credits after positive increments

The bypass-share account may be drawn on every positive test. A
witness then needs at most f, including the case with two orientations.
The fixed edit pays all blocks with five or fewer positive witnesses.
In other blocks we isolate exactly the additional positive-test count.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Polygon.Problem
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}
  {S : q.PriceSeed} {B : q.BlockTrees}

namespace OrientedBlock
variable (b : q.OrientedBlock J H T) (G : Edges n)

def positiveSites := (J ∩ q.ordinary).filter fun U => 0 < b.dirs.weight G U

theorem positive_cap (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ha : b.bypass = J) {U} (hu : U ∈ J ∩ q.ordinary) :
    b.dirs.weight G U - b.dirs.bypassShare G b.bypass U ≤
      if 0 < b.dirs.weight G U then (Column.f:ℝ) else 0 := by
  split
  next hp =>
    have he : Even (crossings U G) := by
      by_contra hn
      rw [HeavyDirections.weight,ite_eq_right hn] at hp
      exact lt_irrefl _ hp
    have h : ∃ V ∈ b.dirs.tests U, 0 < q.testCredit U V := by
      by_contra! hm
      rw [HeavyDirections.weight,ite_eq_left he] at hp
      exact hp.not_ge (sum_nonpos fun V hv => max_le le_rfl (hm V hv))
    obtain ⟨V,hv,hv'⟩ := h
    have hi := q.selected_positive hx hj (b.dirs.tests_sub U) hv hv'
    have hh := q.raw_deficit hx hq hj hu (q.options_sub (b.dirs.tests_sub _ hv))
    have hs := single_le_sum (s := (b.dirs.tests U).filter (fun V => 0 < q.testCredit U V))
      (f:=surcharge x) (fun _ _ => surcharge_nn _) (mem_filter.mpr ⟨hv,hv'⟩)
    rw [HeavyDirections.weight,ite_eq_left he,hi,testCredit,HeavyDirections.bypassShare,ha,
      ite_eq_left (And.intro he (mem_inter.mp hu).1)]
    rw [face] at hh
    linarith only [hh,hs,min_le_right (1:ℝ) (pairSum x U V)]
  next hn =>
    exact sub_nonpos.mpr ((le_of_not_gt hn).trans (b.dirs.bypass_nn G b.bypass U))

theorem effective_price (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ha : b.bypass = J) :
    (b.bill G).unblocked - (b.bill G).dPlus ≤
      (Column.f:ℝ)*(b.positiveSites G).card := by
  rw [b.weight_total G hx hj,positiveSites,mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  change (∑ U ∈ J ∩ q.ordinary, b.dirs.weight G U) -
    (∑ U ∈ J ∩ q.ordinary, b.dirs.bypassShare G b.bypass U) ≤ _
  rw [← sum_sub_distrib]
  exact sum_le_sum fun _ hu => b.positive_cap G hx hq hj ha hu

end OrientedBlock

def RegionalDirections.AllShares (A : RegionalDirections B T) :=
  ∀ J, ∀ hj : J ∈ q.cyclic, (A.blocks J hj).bypass = J

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def modest (J : Finset (Piece n)) : Prop := ∀ h : J ∈ q.cyclic,
  if (J ∩ A.edits G).Nonempty then ((A.blocks J h).positiveSites G).card ≤ 5
  else ∀ e ∈ B.heavy J, 0 < (A.blocks J h).predecessorWeight G e →
    S.book.premium (P.labels e) ≤ ρ+1/3-ζ

theorem modest_gain (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.blocks.blocks)
    (ha : A.AllShares) (hm : P.modest A G J) : P.needed A G J ≤ 0 := by
  rw [needed]
  by_cases he : (J ∩ A.edits G).Nonempty
  · obtain ⟨U,hu⟩ := he
    have hc := (A.edited_test G hj hu).1
    have h := hm hc
    have hn : (J ∩ A.edits G).Nonempty := ⟨U,hu⟩
    rw [ite_eq_left hn] at h
    have hh : (Column.f:ℝ)*((A.blocks J hc).positiveSites G).card ≤
        2*(Column.f:ℝ)+Column.fH+Column.theta := by
      have hp := mul_le_mul_of_nonneg_left (show
        (((A.blocks J hc).positiveSites G).card:ℝ) ≤ 5 by exact_mod_cast h)
        (show (0:ℝ) ≤ Column.f from Incidence.paperPolicy.nonneg)
      exact hp.trans (by norm_num [Column.f,Column.fH,Column.theta])
    rw [ite_eq_left hn,RegionalDirections.blockBill,prior,RegionalDirections.priorAt,
      dite_eq_left hc,dite_eq_left hc]
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos zeta_nn
      (sub_nonpos.mpr (((A.blocks J hc).effective_price G hx hq hc (ha _ hc)).trans hh))).trans
      ((A.blocks J hc).pre_nonnegative G S.book P.labels))
  rw [ite_eq_right he]
  split
  next hc =>
    have h := hm hc
    rw [ite_eq_right he] at h
    rw [(A.blocks J hc).no_premium G S.book P.labels h,RegionalDirections.blockBill,dite_eq_left hc]
    exact sub_nonpos.mpr (mul_nonneg zeta_nn ((A.blocks J hc).bypass_nonnegative G))
  exact le_rfl

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.modest_gain
