import Reservations.ZeroTodayMoments
import Reservations.PaperZeroExceptional

/-!
# §13, the exceptional E singleton test

The complementary triples have opposite sign tests. When the top mark
vanishes, a live edge therefore has two nonzero bits. The Walsh estimate
forces one of the two crossed residuals into the singleton plane.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j k i M u c : J} {p b f t : Bool}

theorem swapTriple (M u c : J) (p f t : Bool) (s : J → Bool) :
    evenSigns M u c p f t s ∨ evenSigns M u c (!p) (!f) (!t) s := by
  have opp (a d : Bool) : pop (decide (a = d)) + pop (decide (a = !d)) = 1 := by
    cases a <;> cases d <;> decide
  have hp := opp (s M) p
  have hf := opp (s u) f
  have ht := opp (s c) t
  simp only [evenSigns,Nat.even_iff]
  omega

theorem oppositeMarks
    (h : D.mark j + D.value M p = D.value u f + D.value c t)
    (h' : D.mark j + D.value M (!p) = D.value u (!f) + D.value c (!t)) :
    D.mark M = D.mark u + D.mark c := by
  calc
    D.mark M = (D.mark j + D.value M p) + (D.mark j + D.value M (!p)) := by
      rw [add_add_add_comm,double_zero,zero_add,D.partner]
    _ = D.mark u + D.mark c := by rw [h,h',add_add_add_comm,D.partner,D.partner]

theorem from_row {v a d : A} (h : v+a=d) : v=a+d := by
  rw [← h,add_left_comm,double_zero,add_zero]

theorem complementary_hit
    (low : D.ht u < D.ht M) (lt : D.ht c < D.ht u)
    (h : D.mark j + D.value M p = D.value u f + D.value c t)
    (h' : D.mark j + D.value M (!p) = D.value u (!f) + D.value c (!t))
    {x : Mask A} (s : J → Bool) (act : x (D.mark j) = 0)
    (top : x (D.mark M) = 0) (upper : x (D.mark u) = 0) :
    D.TripleEvent x s j := by
  have lower : x (D.mark c) = 0 := by
    rwa [oppositeMarks h h',map_add,upper,zero_add] at top
  have mu : M ≠ u := fun e => low.ne (congrArg D.ht e.symm)
  have mc : M ≠ c := fun e => (lt.trans low).ne (congrArg D.ht e.symm)
  have uc : u ≠ c := fun e => lt.ne (congrArg D.ht e.symm)
  rcases swapTriple M u c p f t s with a|a
  · exact ⟨act,M,u,c,p,f,t,mu,mc,uc,from_row h,top,upper,lower,a⟩
  exact ⟨act,M,u,c,!p,!f,!t,mu,mc,uc,from_row h',top,upper,lower,a⟩

variable [Fintype J]

/-- Keep only the exclusions at the type-zero endpoint. -/
def uncovered (D : System I J A) (j k i : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  D.PairEventAt x s j k i b ∧ ¬(full D j x ∨ D.TripleEvent x s j)

def upperCost (D : System I J A) (j k i : J) (b : Bool) :=
  64 * D.mean (fun x s => ind (uncovered D j k i b x s))

theorem exceptional_plane (reg : D.Regular) (hh : D.Distinct)
    (edge : siteEdge D k j (i,b)) (high : 5/2 < upperCost D k j i b)
    (lev : level D k = D.ht M) (lt : D.ht c < D.ht u)
    (h : D.mark k + D.value M p = D.value u f + D.value c t)
    (h' : D.mark k + D.value M (!p) = D.value u (!f) + D.value c (!t)) :
    ∃ a v w, (D.mark k + D.value M a) + D.mark u = D.plane i b v w := by
  have top : D.Top (D.ht M) (D.mark k) := by
    rw [← lev]
    exact D.height_top reg (hh.nz k)
  have lo := D.translate M top p
  have low := D.lower_top (D.repr_top f t lt h) lo
  have below : D.ht i < D.ht M := (shared_below reg hh edge.2 edge.1).trans_eq lev
  by_contra no
  push Not at no
  have test (a : Bool) :
      outside_two (D.mark k + D.value M a + D.mark u) (D.value i b) (D.mark i) :=
    plane_off (no a)
  have other : outside_two (D.mark k + D.value M p + D.mark u + D.mark M)
      (D.value i b) (D.mark i) := by
    rw [add_right_comm _ (D.mark u),add_assoc (D.mark k),D.mark_partner]
    exact test _
  have zc := twice_off_zero reg (value_below_of_lt b below)
    (fun _ ht => D.mark_lower i _ (below.le.trans ht)) top (D.bound M) (D.mark_lower M)
    (D.below_add lo (fun _ ht => D.mark_lower u _ (low.le.trans ht))) (test p) other
  apply high.not_ge
  apply mass_five reg hh (uncovered D k j i b) (fun _ _ e => e.1)
    (below.trans (D.lower_top top (D.mark_lower k)))
    (D.below_add (D.mark_below k) (D.value_below M p)) (D.mark_below u) zc
  intro x s hit zero
  exact ⟨fun a => hit.2 (.inl ⟨hit.1.1,M,p,top,a,zero⟩),
    fun a => hit.2 (.inr (complementary_hit low lt h h' s hit.1.1 zero a))⟩

variable {Z : D.Family}
theorem cost_upper (Z : D.Family) (k i : J) (b : Bool) (z : zeroOwner D j) :
    cost Z j k (i,b) ≤ upperCost D j k i b := by
  change 32 * (2 * D.mean (fun x s => ind (live Z j k i b x s))) ≤ 64 * _
  rw [←mul_assoc,show (32:ℝ)*2=64 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  by_cases hit : live Z j k i b x s
  · have g : uncovered D j k i b x s :=
      ⟨hit.2.1,fun f => hit.2.2.1 (.inr (.inl ⟨no_code z.1,f⟩))⟩
    exact (ind_le_one _).trans (ind_oneP g).ge
  exact (ind_zeroP hit).le.trans (ind_nonneg _)

theorem plane_test (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) :
    PlaneTest Z := by
  intro j k i b M u c p f t _ z _ edge high lev lt h h'
  exact exceptional_plane reg hh edge (high.trans_le (cost_upper Z j i b z)) lev lt h h'

theorem far_zero (reg : D.Regular) (hh : D.Distinct)
    (z : zeroOwner D j) (e : farEdge Z j k) : tripleRate D j = 0 :=
  zero_far reg hh (cross_of_plane hh (plane_test reg hh Z)) z e

theorem far_count (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (z : zeroOwner D j) : (univ.filter (farEdge Z j)).card ≤ 2 :=
  two_far (cross_of_plane hh (plane_test reg hh Z)) z hh

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.plane_test
#print axioms Reservations.Selection.System.Transfer.ZeroData.far_zero
#print axioms Reservations.Selection.System.Transfer.ZeroData.far_count
