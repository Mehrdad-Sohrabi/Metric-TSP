import Reservations.SpokeProjected

/-!
# The scheduled tour measured before inserting the repair edges

The estimate in the certificate rounds a repair edge down to the unit
for its positive contribution. Keeping the full positive contribution
cancels that same edge from the template. This form of (S3) interfaces
directly with the actual edited tree, which has one edge missing at each
reservation.
-/

noncomputable section
namespace Reservations.Incidence.Plan.Interleaved
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 2000000
variable {n m k : ℕ} {P : Plan n m} {E : Interleaved P k}

/-- Complete ordinary links and the current core, without the reserved piece edges. -/
def beforeRepairs (E : Interleaved P k) : Edges n := E.core + copies univ P.a + copies univ P.b

def ordinarySavings (P : Plan n m) (x d : Vec n) :=
  ∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))

def treeCorrection (E : Interleaved P k) (x : Vec n) (q : Equiv.Perm (Fin k)) (u h : Fin k → ℝ) :=
  ∑ i, u i*(h i/2*SwitchesSeq.seqRise (E := E) (q i) x - 1)

def switchBonus (u h s : Fin k → ℝ) :=
  ∑ i, u i*((2-0.734)*(h i-s i)/0.734)

namespace MixedSwitches
variable (S : MixedSwitches E) {x d : Vec n} {i : Fin k} {h u s : ℝ}

theorem core_reward (hx : x ∈ subtourLP n) (g : S.SeqScheduled i x d u h s)
    {F : Fin k → Label n} (hF : seqLegal E S.step F) :
    d (E.edge (S.atTest i)) + u*(h/2*SwitchesSeq.seqRise (E := E) (S.atTest i) x - 1) + u*((2-0.734)*(h-s)/0.734) ≤
      E.benefit x d (S.atTest i) + d (seqOld E S.step F i) - d (F i) := by
  have hu := g.price
  have b : 0 ≤ E.forbidden x (S.atTest i) := sum_nonneg fun e _ => hx.1 _
  have hr := mul_le_mul_of_nonneg_right g.repair b
  have cap : d (F i) ≤ u*(1+s) := by
    rcases hF i with e|e <;> rw [e]
    · exact g.near_price F
    · exact g.far_price F
  have budget : h/2*SwitchesSeq.seqRise (E := E) (S.atTest i) x + (2-0.734)*(h-s)/0.734 ≤
      1 - (1+h)*E.forbidden x (S.atTest i) - s := by
    rw [S.seq_rise g]
    have h0 := g.lower.trans g.upper
    have he := mul_le_mul_of_nonneg_left g.excess h0
    have eq : 1 - (1+h)*E.forbidden x (S.atTest i) - s -
        (h/2*(cutSum x (E.A (S.atTest i))-2*E.forbidden x (S.atTest i))+(2-0.734)*(h-s)/0.734) =
        1-E.forbidden x (S.atTest i) - (h*cutSum x (E.A (S.atTest i)))/2 - (633/367)*h + (266/367)*s := by ring
    apply sub_nonneg.mp
    rw [eq]
    linarith only [g.bad,g.width,g.lower,he]
  unfold benefit
  linarith only [mul_le_mul_of_nonneg_left budget hu.le,hr,g.old_price F hF,cap]

theorem core_tour {c x : Vec n} (hn : 3 ≤ n) (hc : IsMetric c)
    (hx : x ∈ subtourLP n) (d : Vec n) (hd : ∀ e, c e ≤ d e)
    (u h s : Fin k → ℝ) (g : ∀ i, S.SeqScheduled i x d (u i) (h i) (s i))
    (hjoin : ∀ F, seqLegal E S.step F → ∀ i,
      Joined (seqCur E S.step F k + copies (Iio i) E.edge +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) (E.A i) ∧
      Joined (seqCur E S.step F k + copies (Iio i) E.edge +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) (E.B i))
    (hparts : ∀ F, seqLegal E S.step F → ∀ j : Fin m,
      let M := seqCur E S.step F k +
        copies (univ.filter fun i : Fin k => E.pos i ≤ j.val) E.edge +
        copies (Iio j) P.a + copies (Iio j) P.b
      Joined M (P.U j) ∧ Joined M (P.W j) ∧ Joined M (P.C j)) :
    TourAt c (cost d (beforeRepairs E) - ordinarySavings P x d -
      treeCorrection E x S.atTest u h + lpCost c x / 2 - switchBonus u h s) := by
  obtain ⟨F,hF,v,w,hw,ht⟩ := S.seq_tour hn hc hx d hd hjoin hparts
  have pay := sum_le_sum (s := univ) (fun i _ => S.core_reward hx (g i) hF)
  have perm : (∑ i, d (E.edge (S.atTest i))) = ∑ i, d (E.edge i) :=
    Equiv.sum_comp S.atTest (fun i => d (E.edge i))
  rw [sum_add_distrib,sum_add_distrib,perm] at pay
  have full : cost d P.full = cost d (beforeRepairs E) + ∑ i, d (E.edge i) := by
    rw [Plan.full,E.base,beforeRepairs]
    simp only [cost_add,cost_copies]
    ring
  refine ⟨v,w,hw,ht.trans ?_⟩
  unfold ordinarySavings treeCorrection switchBonus
  linarith only [full,pay]

end MixedSwitches

namespace MultilevelSchedule
variable (D : MultilevelSchedule E)

theorem core_tour {c x : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e)
    (u h s : Fin k → ℝ) (b : ∀ i, D.Budget x d i (u i) (h i) (s i)) (r : D.Restoration) :
    TourAt c (cost d (beforeRepairs E) - ordinarySavings P x d -
      treeCorrection E x D.atTest u h + lpCost c x / 2 - switchBonus u h s) := by
    have valid (i) := D.scheduled (b i).test (b i).sep (b i).allow (b i).bad (b i).excess
      (b i).width (b i).lower (b i).upper (b i).price (b i).repair (b i).window
    exact D.switches.core_tour hn hc hx d hd u h s valid
      (fun _ hF i => by
        simpa only [SpokeSchedule.pieceFrame,add_assoc,switches] using
          And.intro (D.ready_join hF (r.piece i).1) (D.ready_join hF (r.piece i).2))
      (fun _ hF j => by
        simpa only [SpokeSchedule.ordinaryFrame,add_assoc,switches] using
          And.intro (D.ready_join hF (r.ordinary j).1) (And.intro
            (D.ready_join hF (r.ordinary j).2.1) (D.ready_join hF (r.ordinary j).2.2)))

end MultilevelSchedule
end Reservations.Incidence.Plan.Interleaved
