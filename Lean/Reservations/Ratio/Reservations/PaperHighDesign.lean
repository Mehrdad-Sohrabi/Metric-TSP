import Reservations.PaperHighValue

/-!
# The two witness events in the high-order estimate of §13

For the special test we additionally exclude the two partners together.
The cost of this event under the inhomogeneous equation is at most
one half of the conditioned mass, as for two ordinary witnesses.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1600000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

def designPair (m a : J) (u v : Bool) (x : Mask A) (s : J → Bool) :=
  (x (D.mark m) = 0 ∧ s m = u) ∨ (x (D.mark a) = 0 ∧ s a = v)

theorem spec_opposite (hh : D.Distinct) (complete : D.Coordinates)
    {i m a : J} (u v : Bool) (ne : m ≠ a) (im : i ≠ m) (ia : i ≠ a) (k : J) :
    D.E 0 (fun x => (1 - miss (D.mark k) x) * (miss (D.mark i) x *
      ∑ s, ind (D.SpecW x s m a u v))) ≤ samples J / 8 := by
  have pt (x) : (1 - miss (D.mark k) x) * (miss (D.mark i) x *
      ∑ s, ind (D.SpecW x s m a u v)) =
      samples J / 2 * (miss (D.mark i) x * miss (D.mark m) x) -
        samples J / 2 * (miss (D.mark i) x * miss (D.mark m) x * miss (D.mark k) x) +
      (samples J / 2 * (miss (D.mark i) x * miss (D.mark a) x) -
        samples J / 2 * (miss (D.mark i) x * miss (D.mark a) x * miss (D.mark k) x)) := by
    rw [D.specW_sum x u v ne]
    ring
  rw [funext pt,D.E_add,D.E_sub,D.E_sub,D.E_mul,D.E_mul,D.E_mul,D.E_mul,
    D.fair_two hh complete im,D.fair_two hh complete ia]
  have h1 := D.E_halving_two complete (D.mark_below i) (D.mark_below m) (D.mark_below k)
  have h2 := D.E_halving_two complete (D.mark_below i) (D.mark_below a) (D.mark_below k)
  rw [D.fair_two hh complete im] at h1
  rw [D.fair_two hh complete ia] at h2
  have hS := samples_pos (J := J)
  nlinarith

theorem design_price (hh : D.Distinct) (g : D.Regular)
    (T : PaperTests J A) {j m a : J} (q : D.SinglePair j)
    (u v : Bool) (am : D.ht a < D.ht m) (mk : D.ht m < D.ht q.i)
    (excl : ∀ x s, ind (D.ExclAt (D.paperRule T) x s q.k q.c) ≤
      ind (D.designPair m a u v x s) + D.testRem T (D.designPair m a u v) q.k q.c x s)
    {r : ℝ} (bound : 7*samples J/32 + 2*D.testCostP T (D.designPair m a u v) q.k q.c ≤
      (5/8 - 4*r)*samples J) : D.HighPrice T q (D.designPair m a u v) r := by
  have im := D.ht_ne (mk.trans q.earlier)
  have ia := D.ht_ne (am.trans (mk.trans q.earlier))
  have ne := D.ht_ne am
  refine ⟨?_,excl,?_,?_⟩
  · intro x s
    simp only [designPair,flip,(D.ht_ne mk).symm,(D.ht_ne (am.trans mk)).symm,↓reduceIte]
  · have h := D.witness_design_homR hh g.complete u v ne im ia (D.mark_below q.i)
    unfold designPair
    linarith only [h]
  · have h := D.witness_designR hh g.complete u v ne im ia
    unfold designPair at *
    linarith only [h,bound]

theorem single_high_price (hh : D.Distinct) (g : D.Regular)
    (T : PaperTests J A) (P : D.DescentA T) {j : J} (q : D.SinglePair j)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (p : D.SinglePair q.k) (hS : D.SingleShapesP T p q.c) :
    ∃ W, D.HighPrice T q W (5/64) := by
  have top := D.repr_top p.c p.b p.earlier (p.pair.trans (add_comm _ _))
  have mk : D.ht p.k < D.ht q.i :=
    (D.unique_top top (D.height_top g (hh.nz q.k))).trans_lt hl
  have price := D.side_ofP hh g.complete P p q.c hS
  obtain ⟨hw,hex,low|high⟩ := price
  · refine ⟨_,D.design_price hh g T q p.c p.b p.earlier mk ?_ ?_⟩
    · exact D.excl_designP T P.toDescentM P.hopp q.k q.c p.earlier
        (p.pair.trans (add_comm _ _)) hw hex _ (fun _ _ h => h)
    · unfold designPair
      linarith only [low]
  · let W := fun x s => D.SpecW x s p.k p.i p.c p.b
    refine ⟨W,?_,?_,?_,?_⟩
    · exact fun _ _ => D.specW_flip (D.ht_ne mk).symm (D.ht_ne (p.earlier.trans mk)).symm
    · exact D.excl_designP T P.toDescentM P.hopp q.k q.c p.earlier
        (p.pair.trans (add_comm _ _)) hw hex W (fun _ _ => D.specW_of)
    · exact D.spec_opposite hh g.complete p.c p.b (D.ht_ne p.earlier)
        (D.ht_ne p.below) (D.ht_ne (p.earlier.trans p.below)) q.i
    · have eq := D.specW_cost hh g.complete p.c p.b (D.ht_ne p.earlier)
        (D.ht_ne p.below) (D.ht_ne (p.earlier.trans p.below))
      have hS := samples_pos (J := J)
      unfold W
      linarith only [eq,high,hS]

end Reservations.Selection.System
