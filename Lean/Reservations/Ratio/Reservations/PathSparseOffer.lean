import Reservations.PathSparsePrice

/-! # Taking the best sparse price over all admissible shortest bypasses

Only the center, two tree neighbors and two bypass ends affect the
objective. The path, the labeled edge and its correctness proof can
therefore be chosen after maximizing over a finite image.
-/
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

def regularOffer (J : Finset (Piece n)) :=
  Packing.best R J (q.eligibleAt (q.portion P.tree J) J G)

def editOffer (G : Edges n) (p t : Piece n) (y : q.EditJump H J U) :=
  1-(Column.theta:ℝ)-Column.rho + Packing.best R J (y.gain G p t) -
    (Column.B:ℝ)*y.oddEnds G

def projected (J : Finset (Piece n))
    (k : Piece n × Piece n × Piece n × Piece n × Piece n) :=
  let (U,p,t,W,V) := k
  1-(Column.theta:ℝ)-Column.rho +
    Packing.best R J (fun X => if X ∈ ({p,t,W,V} : Finset (Piece n)) then 0
      else q.trim (q.portion P.tree J) J G U X) -
    (Column.B:ℝ)*(EditJump.oddEnd G W + EditJump.oddEnd G V)

def claimable (J : Finset (Piece n)) (r : ℝ) : Prop :=
  r = P.offer A G J ∨
  (J ∈ q.cyclic ∧ ¬(J ∩ A.edits G).Nonempty ∧ r = P.regularOffer G J) ∨
  (J ∈ q.cyclic ∧ ∃ U ∈ J ∩ A.edits G, ∃ p t,
    Interior R.graph (q.indexed (q.portion P.tree J)) J U p t ∧
    ∃ y : q.EditJump (q.portion P.tree J) J U, r = editOffer G p t y)

def responses (J : Finset (Piece n)) :=
  (insert (P.offer A G J) (insert (P.regularOffer G J)
    (univ.image (P.projected G J)))).filter (P.claimable A G J)

theorem response_mem {r} (h : P.claimable A G J r) : r ∈ P.responses A G J := by
  refine mem_filter.mpr ⟨?_,h⟩
  rw [mem_insert,mem_insert]
  rcases h with e|⟨_,_,e⟩|⟨_,U,_,p,t,_,y,rfl⟩
  · exact .inl e
  · exact .inr (.inl e)
  exact .inr (.inr (mem_image.mpr ⟨(U,p,t,y.route.a,y.route.b),mem_univ _,rfl⟩))

def topOffer (J : Finset (Piece n)) := (P.responses A G J).max'
  ⟨_,P.response_mem A G (J:=J) (.inl rfl)⟩

theorem offer_le {r} (h : P.claimable A G J r) : r ≤ P.topOffer A G J :=
  le_max' _ _ (P.response_mem A G h)

def sparseGap (J : Finset (Piece n)) :=
  P.pendingGap A G J + P.offer A G J - P.topOffer A G J

theorem sparse_le (J) : P.sparseGap A G J ≤ P.pendingGap A G J :=
  sub_le_iff_le_add.mpr (add_le_add le_rfl (P.offer_le A G (.inl rfl)))

theorem respond_sparse (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.blocks.blocks) :
    ∃ D : P.Decision A G J, R.price*P.improved A G J ≤ P.credit J D.kit ∧
      R.price*P.topOffer A G J + R.price*(Column.B:ℝ)*D.ends ≤ P.credit J D.kit := by
  have hp : P.claimable A G J (P.topOffer A G J) :=
    (mem_filter.mp (show P.topOffer A G J ∈ P.responses A G J from max'_mem _ _)).2
  have hs : 0 ≤ R.price := (d.positive R.level).le
  rcases hp with he|⟨hc,hn,he⟩|⟨hc,U,hu,p,t,a,y,he⟩
  · rw [he]
    exact P.respond A G hx hq ha hj
  · obtain ⟨D,hD⟩ := P.achieve A G hx hq ha hj
    obtain ⟨K,hK⟩ := P.sparse_regular A G hx hc hn
    rw [he,regularOffer]
    rcases le_total (P.credit J D.kit) (P.credit J K.kit) with h|h
    · refine ⟨K,hD.trans h,?_⟩
      rw [K.unedited hn,mul_zero,add_zero]
      exact hK
    refine ⟨D,hD,?_⟩
    rw [D.unedited hn,mul_zero,add_zero]
    exact hK.trans h
  obtain ⟨D,hD,_,hD'⟩ := P.end_choice A G hx hq ha hc hu a y
  obtain ⟨K,hK',hK⟩ := P.sparse_edited A G hx hc hu a y
  have compare (M : P.Decision A G J) (hm : M.ends ≤ y.oddEnds G) :
      R.price*P.topOffer A G J + R.price*(Column.B:ℝ)*M.ends ≤ P.credit J K.kit := by
    rw [he,editOffer]
    linarith only [hK,mul_le_mul_of_nonneg_left hm (mul_nonneg hs Schedules.quoted_B_nn)]
  rcases le_total (P.credit J D.kit) (P.credit J K.kit) with h|h
  · exact ⟨K,hD.trans h,compare K hK'⟩
  exact ⟨D,hD,(compare D hD').trans h⟩

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.respond_sparse
