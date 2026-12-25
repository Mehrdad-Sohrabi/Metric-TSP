import Reservations.PaperZeroPlane

/-!
# The geometric conclusion of the exceptional singleton test

The only dependence needed in the high-cost E case is membership
of either shifted residual in the singleton plane. Zero and slots
are impossible by the highest pivot and three-slot independence.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i u c : J} {b : Bool}

/-- Only the local mask/sign implication is left to check. -/
def PlaneTest (Z : D.Family) := ∀ j k i b M u c p f t,zeroOwner D j → zeroOwner D k →
  band D k = .E → siteEdge D k j (i,b) → 5/2 < cost Z k j (i,b) →
  level D k = D.ht M → D.ht c < D.ht u →
  D.mark k + D.value M p = D.value u f + D.value c t →
  D.mark k + D.value M (!p) = D.value u (!f) + D.value c (!t) →
  ∃ a v w, (D.mark k + D.value M a) + D.mark u = D.plane i b v w

theorem plane_mark (hh : D.Distinct) {f t : Bool} {v w : F}
    (lt : D.ht c < D.ht u) (e : D.value u f + D.value c t = D.plane i b v w) :
    D.mark i = D.value u f + D.value c t := by
  rcases D.plane_values i b v w with z|a|⟨l,h⟩
  · have top := D.repr_top f t lt e.symm
    exact (one_ne_zero (top.2.symm.trans (by rw [z,map_zero]))).elim
  · exact a.symm.trans e.symm
  exact (slot_add_slot_ne hh _ _ _ _ _ _ (e.trans h)).elim

theorem exceptional_shape (h : band D k = .E) : complementary D k := by
  unfold band at h
  split_ifs at h
  assumption

theorem cross_of_plane (hh : D.Distinct) (test : PlaneTest Z) : CrossTest Z := by
  intro j k i b y z h e high
  obtain ⟨M,u,c,p,f,t,lev,lt,left,right⟩ := exceptional_shape h
  obtain ⟨a,v,w,eq⟩ := test _ _ _ _ _ _ _ _ _ _ y z h e high lev lt left right
  refine ⟨M,e.1.trans lev,u,c,?_⟩
  by_cases d : a = p
  · rw [d,left,add_right_comm,D.mark_partner] at eq
    exact ⟨p,f,t,lt,left,right,plane_mark hh lt eq⟩
  rw [bool_neP d,right,add_right_comm,D.mark_partner,Bool.not_not] at eq
  refine ⟨!p,!f,!t,lt,right,?_,?_⟩
  · simpa only [Bool.not_not] using left
  simpa only [Bool.not_not] using plane_mark hh lt eq

/-- These are the remaining mask and sign inequalities in the type-zero table. -/
structure LocalTests (Z : D.Family) : Prop where
  plane : PlaneTest Z
  low : ∀ j k,zeroOwner D j → zeroOwner D k → adj D j k → focus (band D j) →
      tripleRate D k ≤ 7/32
  star : ∀ j k r,zeroOwner D j → zeroOwner D k → siteEdge D j k r →
      band D j = .star → cost Z j k r ≤ 11/4
  saving : Discount Z
  high : (chart Z (fun _ => 0)).Positive

theorem LocalTests.checks (reg : D.Regular) (hh : D.Distinct) (p : LocalTests Z) :
    Checks Z :=
  ⟨neighbors_of_crossed reg hh (cross_of_plane hh p.plane) p.low p.star,p.saving,p.high⟩

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.LocalTests.checks
