import CloudCoverCanonicalDecode
import CloudCoverCanonicalSigns
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Signed comparison to the exact grouped repair guarantee.
The only remaining subroutines here are the reduced test table
and sampling for the second comparison. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Fair.Search

def signer (make : Book → Reduction) (f : Second) : Signer :=
  fun x => (candidates make f (book x)).map (decode x.2)

end Reservations.Paper.DirectedLP.PhysicalData

noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase Paths.Graphic
open scoped Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 9200

variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {c : Vec n} {budget : ℝ}

open Fair.Search

theorem metric_cast {d : Prices n} (hd : Metric d) : IsMetric (realCost d) := by
  refine ⟨fun e => Rat.cast_nonneg.mpr (hd.nonneg _),?_⟩
  intro i j k
  unfold realCost
  exact_mod_cast hd.triangle i j k

namespace Record
variable (P : Record G u)

theorem achieved (d : Prices n) (y : Selection.Mask (P.A.Chord → F)) :
    P.D.val (P.free d) (P.high d) (P.secondSlot d) (P.markCost d) y =
      G.score (realCost d) (P.R.read (asBool ∘ y)) := by
  rw [Selection.System.val,P.value_eq,
    G.score_eq _ _ _ (by simp [asBool]) (P.chosen_marks y)]
  apply sum_congr rfl
  intro a _
  change P.W d a * Parity.bit (y a) = P.W d a * Cover.bit (asBool (y a))
  rcases Parity.binary (y a) with e|e <;> simp [e,Parity.bit,Cover.bit,asBool]

theorem mark_nz (i : Fin m) : P.R.mark i ≠ 0 := by
  rw [← sum_eq P.A P.f]
  exact nonzero P.A P.f P.del P.cut i

theorem selected (d : Prices n) (hd : IsMetric (realCost d)) (hm : G.Cheapest (realCost d))
    (hmin : G.minimum (realCost d) ≤ mu)
    (cost : p*G.physical (realCost d) + (2-3*p)*G.minimum (realCost d) ≤ budget)
    {z : Fair.Bits} {y : Selection.Mask (P.A.Chord → F)}
    (h : Encoded P.D (P.row d) z y)
    (won : pHat * P.D.evaluation (P.free d) (P.high d) (P.secondSlot d) (P.markCost d)
      (fun _ => 1) ≤ P.D.val (P.free d) (P.high d) (P.secondSlot d) (P.markCost d) y) :
    Selected (realCost d) u (decode u z) (budget + (Column.debit:ℝ)) := by
  refine .ofRows (P.decisions h) P.off P.span (P.chosen_even y) ?_
  have cp : (Column.debit:ℝ) = mu*(p-pHat) := by
    norm_num [Column.debit,Column.mu,Column.rho,Column.piHat,Column.p,Cover.mu,Cover.p,Cover.pHat]
  rw [cp]
  refine le_trans (price_bound (G.two_minimum_le _ hd hm) hmin ?_) (add_le_add_left cost _)
  rw [P.value_eq,P.achieved] at won
  simp only [mul_one] at won
  exact le_trans (mul_le_mul_of_nonneg_left (G.total_le _ hd hm P.R P.mark_nz)
    (by norm_num [pHat])) won

end Record

theorem signer_correct {make : Book → Reduction} {f : Second}
    (hp : ProjectionMaker make) (hf : SecondGuarantee f) :
    SignGuarantee (signer make f) := by
  intro n m d hd u least budget hg
  cases arranged hg with
  | actual P hm hmin cost =>
    have h := metric_cast hd
    obtain ⟨z,hz,y,hy,won⟩ := (P.reads d).candidates_spec hp hf P.verified
      (fun _ => P.below _) (P.allowed d) (P.single d) (P.mark_nonneg d h)
    exact ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,P.selected d h hm hmin cost hy won⟩

end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.signer_correct
