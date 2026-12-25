import CloudJointSoftBase
import CloudJointSoftHalf

/-! # The unedited soft optimizer suffices for every baseline

No sparse packing or two-color search is needed at runtime. Their
values are certified by the ordinary soft optimization already used to
price the returned decision. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 2400000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem soft_base (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hn : ¬(J ∩ A.edits G).Nonempty) {cap : ℝ}
    (cap_ge : ∀ (b : q.HardChoice (q.portion P.tree J) J) (r : b.Release),
      (∀ V ∈ b.selected, Even (crossings V G)) → P.softScore r ∅ ≤ cap) :
    R.price * P.improved A G J ≤ cap ∧
    R.price * P.bestOffer A G J ≤ cap := by
  let w := q.eligibleAt (q.portion P.tree J) J G
  have active (V) (h : 0 < w V) : Even (crossings V G) ∧
      0 < q.prize (q.portion P.tree J) J V := by
    unfold w eligibleAt at h
    split at h
    · exact ⟨‹_›,h⟩
    exact (lt_irrefl _ h).elim
  have value (V) (_ : V ∈ J) (h : 0 < w V) : w V = P.survivor (J:=J) ∅ V := by
    simp [w,eligibleAt,survivor,(active V h).1]
  obtain ⟨packed,third⟩ := P.sparse_score hx hj w (fun V _ h => (active V h).2)
    value (fun _ _ _ _ _ => notMem_empty _) (fun b r pos =>
      cap_ge b r (fun V hv => (active V (pos V hv)).1))
  have half := P.clear_half hx hj G ∅ w (by
    intro V _ pos
    rw [clearPart] at pos ⊢
    split
    · rfl
    next h => rw [ite_eq_right h] at pos; exact (lt_irrefl _ pos).elim)
  rw [q.clear_and_chord] at half
  have hs : 0 < R.price := d.positive _
  have improved' : R.price * P.improved A G J ≤ cap := by
    rw [improved,ite_eq_left hj,mul_max_of_nonneg _ _ hs.le,
      allowance,ite_eq_right hn,ite_eq_left hj,withHalves,ite_eq_right hn]
    exact max_le third ((mul_le_mul_of_nonneg_left half hs.le).trans packed)
  have top : R.price * P.topOffer A G J ≤ cap := by
    have claim : P.claimable A G J (P.topOffer A G J) :=
      (mem_filter.mp (show P.topOffer A G J ∈ P.responses A G J from max'_mem _ _)).2
    rcases claim with eq|⟨_,_,eq⟩|⟨_,U,hu,_⟩
    · rw [eq,P.no_edit A G hx hn]; exact improved'
    · rw [eq]; exact packed
    exact (hn ⟨U,hu⟩).elim
  refine ⟨improved',?_⟩
  have physical' : P.physical A G J (P.bestOffer A G J) :=
    (mem_filter.mp (show P.bestOffer A G J ∈ (P.choices A G J).filter (P.physical A G J)
      from max'_mem _ _)).2
  rcases physical' with eq|⟨_,_,b,r,par,eq⟩|⟨_,U,hu,_⟩
  · rw [eq]; exact top
  · rw [eq,mul_div_cancel₀ _ hs.ne']; exact cap_ge b r par
  exact (hn ⟨U,hu⟩).elim

theorem soft_optimal_ordinary (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hn : ¬(J ∩ A.edits G).Nonempty)
    {b : q.HardChoice (q.portion P.tree J) J} (r : b.Release)
    (opt : ∀ (b' : q.HardChoice (q.portion P.tree J) J) (r' : b'.Release),
      (∀ V ∈ b'.selected, Even (crossings V G)) → P.softScore r' ∅ ≤ P.softScore r ∅)
    (D : P.Decision A G J) (price : P.softScore r ∅ ≤ D.earned) :
    R.price * P.improved A G J ≤ D.earned ∧
    R.price * P.bestOffer A G J + R.price*(Column.B:ℝ)*D.ends ≤ D.earned := by
  rw [D.unedited hn,mul_zero,add_zero]
  exact P.soft_base A G hx hj hn (fun b' r' par => (opt b' r' par).trans price)

theorem soft_noncyclic (hx : x ∈ subtourLP n) (hj : J ∉ q.cyclic)
    (hn : ¬(J ∩ A.edits G).Nonempty) :
    P.improved A G J = 0 ∧ P.bestOffer A G J = 0 := by
  have improved' : P.improved A G J = 0 := by simp [improved,allowance,hj,hn]
  have claim : P.claimable A G J (P.topOffer A G J) :=
    (mem_filter.mp (show P.topOffer A G J ∈ P.responses A G J from max'_mem _ _)).2
  have physical' : P.physical A G J (P.bestOffer A G J) :=
    (mem_filter.mp (show P.bestOffer A G J ∈ (P.choices A G J).filter (P.physical A G J)
      from max'_mem _ _)).2
  simp only [physical,claimable,hj,false_and,or_false] at physical' claim
  exact ⟨improved',physical'.trans (claim.trans ((P.no_edit A G hx hn).trans improved'))⟩

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.soft_optimal_ordinary
#print axioms Reservations.Bands.Region.Schedule.PriceRun.soft_noncyclic
