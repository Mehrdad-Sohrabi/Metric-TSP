import Reservations.PathAdvancePeak

/-! # Quantitative margin from a two-coloring of the eligible support -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Paths.Global Exposure
open Paths.Polygon.Problem (ζ)
set_option maxHeartbeats 4300000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {W U : Piece n}
  {B : q.BlockTrees} {S : q.PriceSeed}

namespace Packing

theorem exact_half (w : Piece n → ℝ) (h : twoColors R J w) :
    (∑ U ∈ J, w U)/2 ≤ best R J w := by
  obtain ⟨P,sep⟩ := h
  let F := J.filter fun U => 0 < w U
  have side (p : Piece n → Prop) [DecidablePred p] (hp : ∀ U V, p U → p V → (P U ↔ P V)) :
      (∑ U ∈ F.filter p, w U) ≤ best R J w := by
    refine dominates R w ((filter_subset _ _).trans (filter_subset _ _)) ?_
      (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
    intro U hu V hv he
    obtain ⟨hu,hpu⟩ := mem_filter.mp hu
    obtain ⟨hv,hpv⟩ := mem_filter.mp hv
    obtain ⟨hu,hw⟩ := mem_filter.mp hu
    obtain ⟨hv,hw'⟩ := mem_filter.mp hv
    exact sep U hu hw V hv hw' he (hp U V hpu hpv)
  have h₁ := side P (fun _ _ hp hq => iff_of_true hp hq)
  have h₂ := side (fun U => ¬P U) (fun _ _ hp hq => iff_of_false hp hq)
  have h₃ : (∑ U ∈ J, w U) ≤ ∑ U ∈ F, w U := by
    unfold F
    rw [sum_filter]
    exact sum_le_sum fun U _ => by split; exact le_rfl; exact le_of_not_gt ‹_›
  have hsum : (∑ U ∈ F, w U) ≤ best R J w + best R J w :=
    (sum_filter_add_sum_filter_not F P w).symm.trans_le (add_le_add h₁ h₂)
  linarith only [h₃,hsum]

end Packing

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def simpleEligible (J : Finset (Piece n)) :=
  Packing.twoColors R J (q.eligibleAt (q.portion P.tree J) J G) ∨
    q.chordWeight (q.portion P.tree J) J G ≤ 0.05 * P.reduced A G J

theorem no_edit_half (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (no : ¬(J ∩ A.edits G).Nonempty) (cheap : P.simpleEligible A G J) :
    0.475*P.lightScore A G J ≤ P.bestOffer A G J := by
  refine le_trans (mul_le_mul_of_nonneg_left (P.lightScore_le A G hx hj) (by norm_num)) ?_
  have h : P.reduced A G J ≤ q.eligibleSum (q.portion P.tree J) J G := by
    rw [reduced,RegionalDirections.editExcess,not_nonempty_iff_eq_empty.mp no,sum_empty,
      sub_zero,RegionalDirections.blockBill,dite_eq_left hj]
    exact (sub_le_self _ ((A.blocks J hj).bypass_nonnegative G)).trans
      ((A.blocks J hj).positive_le G hx hj)
  rcases cheap with color|less
  · have ht := (P.offer_le A G (J:=J) (.inr (.inl ⟨hj,no,rfl⟩))).trans
      (P.physical_le A G (.inl rfl))
    have best : q.eligibleSum (q.portion P.tree J) J G/2 ≤ P.regularOffer G J :=
      Packing.exact_half _ color
    linarith only [ht,h,best,q.eligible_nn (q.portion P.tree J) J G]
  have ht := (P.offer_le A G (J:=J) (.inl rfl)).trans (P.physical_le A G (.inl rfl))
  rw [P.no_edit A G hx no,improved,ite_eq_left hj] at ht
  have hh := (max_le_iff.mp ht).2
  rw [withHalves,ite_eq_right no] at hh
  linarith only [h,less,hh]

theorem edit_half (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.cyclic) (edit : (J ∩ A.edits G).Nonempty) (cheap : P.simpleEligible A G J) :
    ζ*P.lightScore A G J + (Column.B:ℝ)*(J ∩ A.edits G).card + 0.04 ≤ P.bestOffer A G J := by
  obtain ⟨U,hu⟩ := edit
  have hb := (mem_filter.mp hj).1
  have hne : (J ∩ A.edits G).Nonempty := ⟨U,hu⟩
  have heq : J ∩ A.edits G = {U} :=
    eq_singleton_iff_unique_mem.mpr ⟨hu,fun _ h' => card_le_one.mp (A.one_per_block G hb) _ h' _ hu⟩
  have goal := mul_le_mul_of_nonneg_left (P.lightScore_le A G hx hj) zeta_nn
  rw [heq,card_singleton,Nat.cast_one,mul_one]
  refine le_trans (add_le_add (add_le_add goal le_rfl) le_rfl) ?_
  rcases cheap with color|less
  · have hh := A.edited_here G hb hu
    rw [RegionalDirections.blockedIn,dite_eq_left hj] at hh
    obtain ⟨p,hp⟩ := (mem_filter.mp hh).2.2
    obtain ⟨_,_,t,a,_⟩ := q.options_mem.mp ((A.blocks J hj).dirs.tests_sub _ hp)
    obtain ⟨y⟩ := q.min_jump hj (P.atTree hb) a
    have trim : Packing.twoColors R J (y.gain G p t) := by
      apply color.mono
      intro V _ hv
      obtain ⟨_,par,prize,_⟩ := y.gain_info hx hv
      rwa [eligibleAt,ite_eq_left par]
    have ht := (P.offer_le A G (J:=J) (.inr (.inr ⟨hj,U,hu,p,t,a,y,rfl⟩))).trans
      (P.physical_le A G (.inl rfl))
    have ho := (A.edited_test G hb hu).2.1
    have hw := (A.blocks J hj).edit_loss G y hx hq hj (P.atTree hb) a ho (ha J hj) hp
    have he : (Column.B:ℝ) = Column.f*ζ := by simp [Column.B,ζ]
    have gap : ζ*(2*(Column.f:ℝ)+Column.fH+Column.theta)+3*(Column.B:ℝ)+0.04 ≤
        1-(Column.theta:ℝ)-Column.rho := by
      norm_num [ζ,Column.f,Column.fH,Column.theta,Column.B,Column.rho,Column.zeta,Column.mu]
    rw [reduced,RegionalDirections.editExcess,heq,sum_singleton,RegionalDirections.blockBill,
      dite_eq_left hj,he]
    rw [editOffer,he] at ht
    rw [he] at gap
    linarith only [mul_le_mul_of_nonneg_left hw zeta_nn,ht,gap,Packing.half _ trim]
  have ht := (P.offer_le A G (J:=J) (.inl rfl)).trans (P.physical_le A G (.inl rfl))
  rw [offer] at ht
  have hh := (max_le_iff.mp ht).1
  rw [improved,ite_eq_left hj,sub_le_iff_le_add] at hh
  have hh' := (max_le_iff.mp hh).2
  rw [withHalves,ite_eq_left hne,heq,card_singleton,Nat.cast_one] at hh'
  have hn : 0 ≤ P.reduced A G J := by
    linarith only [less,show 0 ≤ q.chordWeight (q.portion P.tree J) J G from
      sum_nonneg fun V _ => q.chord_nn _ _ _ _]
  have rate : ζ ≤ 0.475 := by norm_num [ζ,Column.zeta,Column.mu,Column.rho]
  have gap : (Column.B:ℝ)*3+0.04 ≤
      1-(Column.theta:ℝ)-Column.rho-2*(Column.f:ℝ) := by
    norm_num [Column.f,Column.theta,Column.B,Column.rho,Column.zeta,Column.mu]
  have cover : P.reduced A G J ≤ (A.blockBill G J).unblocked - (A.blockBill G J).dPlus :=
    sub_le_self _ (A.editExcess_nn G hx J)
  linarith only [less,hh',gap,cover,mul_le_mul_of_nonneg_right rate hn]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.no_edit_half
#print axioms Reservations.Bands.Region.Schedule.PriceRun.edit_half
