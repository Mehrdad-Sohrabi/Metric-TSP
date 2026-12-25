import Reservations.PathSoftDecision

/-! # Finite best physical score over all hard-independent releases -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}
  {U V W p t : Piece n} {l : Label q.final.card → Label n} {G : Edges n}
  {e : Label q.final.card} {z : q.EditJump H J U}

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def menuScore (J : Finset (Piece n))
    (k : Finset (Piece n) × Finset (Piece n) × (Piece n → Label q.final.card) ×
      (Piece n → Label n) × (Piece n → Finset (Piece n))) :=
  let (F,D,take,repair,ban) := k
  ((∑ V ∈ D, (c (P.labels (take V)) -
    c (repair V) * (1 - q.prize (q.portion P.tree J) J V +
       (∑ X ∈ F, q.bond q.F V X) + ∑ W ∈ ban V, pairSum x V W))) +
    ∑ V ∈ D, P.surchargeAt (take V))/R.price

def editScore (G : Edges n) (k : Piece n × Piece n) :=
  1-(Column.theta:ℝ)-Column.rho -
    (Column.B:ℝ)*(EditJump.oddEnd G k.1 + EditJump.oddEnd G k.2)

def choices (J : Finset (Piece n)) :=
  let ordinary := univ.image (P.menuScore J)
  insert (P.topOffer A G J) (ordinary ∪ Finset.image₂ (·+·) (univ.image (editScore G)) ordinary)

def physical (J : Finset (Piece n)) (r : ℝ) : Prop :=
  r = P.topOffer A G J ∨
  (J ∈ q.cyclic ∧ ¬(J ∩ A.edits G).Nonempty ∧
    ∃ b : q.HardChoice (q.portion P.tree J) J, ∃ z : b.Release,
      (∀ V ∈ b.selected, Even (crossings V G)) ∧ r = P.softScore z ∅ / R.price) ∨
  (J ∈ q.cyclic ∧ ∃ U ∈ J ∩ A.edits G, ∃ p t,
    Interior R.graph (q.indexed (q.portion P.tree J)) J U p t ∧
    ∃ y : q.EditJump (q.portion P.tree J) J U, ∃ m : SoftEdit y G p t,
    r = editScore G (y.route.a,y.route.b) + P.softScore m.r {U}/R.price)

theorem physical_mem {r} (h : P.physical A G J r) :
    r ∈ (P.choices A G J).filter (P.physical A G J) := by
  have hh {b : q.HardChoice (q.portion P.tree J) J} (z : b.Release)
      (F : Finset (Piece n)) : P.softScore z F / R.price ∈ univ.image (P.menuScore J) :=
    mem_image.mpr ⟨(F,b.selected,z.take,z.repair F P.labels,b.forbidden),mem_univ _,rfl⟩
  refine mem_filter.mpr ⟨?_,h⟩
  unfold choices
  rw [mem_insert,mem_union]
  rcases h with h|⟨_,_,_,z,_,rfl⟩|⟨_,U,_,p,t,_,y,m,rfl⟩
  · exact .inl h
  · exact .inr (.inl (hh z ∅))
  exact .inr (.inr (mem_image₂.mpr ⟨_,mem_image_of_mem (editScore G)
    (mem_univ (y.route.a,y.route.b)),_,hh m.r {U},rfl⟩))

def bestOffer (J : Finset (Piece n)) :=
  ((P.choices A G J).filter (P.physical A G J)).max'
    ⟨_,P.physical_mem A G (J:=J) (.inl rfl)⟩

theorem physical_le {r} (h : P.physical A G J r) : r ≤ P.bestOffer A G J :=
  le_max' _ _ (P.physical_mem A G h)

def softGap (J : Finset (Piece n)) :=
  P.sparseGap A G J + P.topOffer A G J - P.bestOffer A G J

theorem soft_le (J) : P.softGap A G J ≤ P.sparseGap A G J :=
  sub_le_iff_le_add.mpr (add_le_add le_rfl (P.physical_le A G (.inl rfl)))

theorem respond_soft (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full)
    (ha : A.AllShares) (hj : J ∈ q.blocks.blocks) :
    ∃ D : P.Decision A G J, R.price*P.improved A G J ≤ D.earned ∧
      R.price*P.bestOffer A G J + R.price*(Column.B:ℝ)*D.ends ≤ D.earned := by
  have hp : P.physical A G J (P.bestOffer A G J) :=
    (mem_filter.mp (show P.bestOffer A G J ∈ (P.choices A G J).filter (P.physical A G J)
      from max'_mem _ _)).2
  have hs : 0 < R.price := d.positive R.level
  rcases hp with he|⟨hJ,hn,b,r,par,he⟩|⟨hJ,U,hu,p,t,a,y,m,he⟩
  · rw [he]
    obtain ⟨D,hD,hE⟩ := P.respond_sparse A G hx hq ha hj
    exact ⟨D,hD.trans D.covers,hE.trans D.covers⟩
  · obtain ⟨D,hD⟩ := P.achieve A G hx hq ha hj
    obtain ⟨K,hK⟩ := P.soft_regular A G hc hx hJ hn r par
    rw [he,mul_div_cancel₀ _ hs.ne']
    rcases le_total D.earned K.earned with h|h
    · exact ⟨K,(hD.trans D.covers).trans h,by rw [K.unedited hn,mul_zero,add_zero]; exact hK⟩
    exact ⟨D,hD.trans D.covers,by rw [D.unedited hn,mul_zero,add_zero]; exact hK.trans h⟩
  obtain ⟨D,hD,_,hD'⟩ := P.end_choice A G hx hq ha hJ hu a y
  obtain ⟨K,hK',hK⟩ := P.soft_edited A G hc hx hJ hu a m
  have compare (M : P.Decision A G J) (hm : M.ends ≤ y.oddEnds G) :
      R.price*P.bestOffer A G J + R.price*(Column.B:ℝ)*M.ends ≤ K.earned := by
    rw [he,mul_add,mul_div_cancel₀ _ hs.ne',editScore]
    unfold EditJump.oddEnds at hm
    dsimp only
    linarith only [hK,mul_le_mul_of_nonneg_left hm (mul_nonneg hs.le Schedules.quoted_B_nn)]
  rcases le_total D.earned K.earned with h|h
  · exact ⟨K,(hD.trans D.covers).trans h,compare K hK'⟩
  exact ⟨D,hD.trans D.covers,(compare D hD').trans h⟩

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.respond_soft
