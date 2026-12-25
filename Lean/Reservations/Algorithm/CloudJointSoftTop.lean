import CloudJointSoftEdited
import CloudJointSoftOrdinary

/-! # Simultaneous physical and baseline bounds on the returned decision

The first comparison is local to the winning bypass. The second uses
the endpoint-adjusted price across all bypasses with the same center.
The sparsity and two-color witnesses are only needed in the proof.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3100000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U p t : Piece n}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

/-- A monetary ceiling on every endpoint-adjusted gain for one center. -/
def AboveEdit (J : Finset (Piece n)) (U : Piece n) (cap : ℝ) : Prop :=
  ∀ {p t}, Interior R.graph (q.indexed (q.portion P.tree J)) J U p t →
    ∀ (y : q.EditJump (q.portion P.tree J) J U) (m : SoftEdit y G p t),
      R.price*(1-(Column.theta:ℝ)-Column.rho) + P.softScore m.r {U} -
        R.price*(Column.B:ℝ)*y.oddEnds G ≤ cap

theorem soft_ceiling (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ A.edits G)
    {cap : ℝ} (won : P.AboveEdit G J U cap) :
    R.price * P.bestOffer A G J ≤ cap := by
  have hb := (mem_filter.mp hj).1
  have hs : 0 < R.price := d.positive _
  have he : (J ∩ A.edits G).Nonempty := ⟨U,hu⟩
  have heq : J ∩ A.edits G = {U} :=
    eq_singleton_iff_unique_mem.mpr ⟨hu,fun _ h' => card_le_one.mp (A.one_per_block G hb) _ h' _ hu⟩
  have jump {p t} (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U p t)
      (y : q.EditJump (q.portion P.tree J) J U) :=
    P.soft_jump A G hx hq ha hj hu a y (cap:=cap + R.price*(Column.B:ℝ)*y.oddEnds G)
      (fun m => sub_le_iff_le_add.mp (won a y m))
  have base : R.price * P.offer A G J ≤ cap := by
    obtain ⟨_,ho,_,_⟩ := A.edited_test G hb hu
    have hh := A.edited_here G hb hu
    rw [RegionalDirections.blockedIn,dite_eq_left hj] at hh
    obtain ⟨v,hv⟩ := (mem_filter.mp hh).2.2
    obtain ⟨_,_,w,a,_⟩ := q.options_mem.mp ((A.blocks J hj).dirs.tests_sub _ hv)
    let tree := P.atTree hb
    obtain ⟨y⟩ := q.min_jump hj tree a
    obtain ⟨h₁,h₂,_⟩ := jump a y
    have h := (A.blocks J hj).edit_loss G y hx hq hj tree a ho (ha J hj) hv
    rw [offer,reduced,RegionalDirections.editExcess,heq,card_singleton,Nat.cast_one,
      sum_singleton,mul_one,mul_one,mul_one,RegionalDirections.blockBill,dite_eq_left hj]
    exact (add_le_add_iff_right _).mp (offer_algebra hs.le (y.at_most_two G) h₁ h₂ _ (sub_le_iff_le_add.mpr h))
  have top : R.price * P.topOffer A G J ≤ cap := by
    have claim : P.claimable A G J (P.topOffer A G J) :=
      (mem_filter.mp (show P.topOffer A G J ∈ P.responses A G J from max'_mem _ _)).2
    rcases claim with eq|⟨_,no,_⟩|⟨_,V,hv,r,s,a,y,eq⟩
    · rw [eq]; exact base
    · exact (no he).elim
    have same : V = U := mem_singleton.mp (heq ▸ hv)
    subst V
    rw [eq,editOffer,mul_sub,←mul_assoc]
    exact sub_le_iff_le_add.mpr (jump a y).2.2
  have physical' : P.physical A G J (P.bestOffer A G J) :=
    (mem_filter.mp (show P.bestOffer A G J ∈ (P.choices A G J).filter (P.physical A G J)
      from max'_mem _ _)).2
  rcases physical' with eq|⟨_,no,_⟩|⟨_,V,hv,r,s,a,y,m,eq⟩
  · rw [eq]; exact top
  · exact (no he).elim
  have same : V = U := mem_singleton.mp (heq ▸ hv)
  subst V
  rw [eq,mul_add,mul_div_cancel₀ _ hs.ne',editScore]
  have bound := won a y m
  unfold EditJump.oddEnds at bound
  dsimp only
  linarith only [bound]

theorem soft_optimal_edit (hx : x ∈ subtourLP n) (hq : q.Full) (ha : A.AllShares)
    (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ A.edits G)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U p t)
    {y : q.EditJump (q.portion P.tree J) J U} (m : SoftEdit y G p t)
    (opt : ∀ m' : SoftEdit y G p t, P.softScore m'.r {U} ≤ P.softScore m.r {U})
    (D : P.Decision A G J)
    (price : R.price*(1-(Column.theta:ℝ)-Column.rho) + P.softScore m.r {U} ≤ D.earned)
    (won : P.AboveEdit G J U (D.earned - R.price*(Column.B:ℝ)*D.ends)) :
    R.price * P.improved A G J ≤ D.earned ∧
    R.price * P.bestOffer A G J + R.price*(Column.B:ℝ)*D.ends ≤ D.earned :=
  ⟨(P.soft_jump A G hx hq ha hj hu a y (cap:=D.earned)
      (fun s => (add_le_add le_rfl (opt s)).trans price)).1,
    le_sub_iff_add_le.mp (P.soft_ceiling A G hx hq ha hj hu won)⟩

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.soft_optimal_edit
