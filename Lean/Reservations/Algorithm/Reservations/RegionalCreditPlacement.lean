import Reservations.SiteExtraCover
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §12. The extra credit must be realized on the same child trees.
Only edges disjoint from the fixed placement can receive it. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 800000
set_option maxRecDepth 8800
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : D.Schedules hx} {Z : SiteRequests L} {C : ChildTrees D}

def CreditPlacement (rx : RationalData x) (H : Z.Selection) (a : Fin L.m → ℝ)
    (A : ExtraAttachments L) (extra : ℝ) : Prop :=
  ∀ F : Grid.Blocks L, ∃ C : ChildTrees D,
    H.LowAdditional C (A.far a) A.inc (A.en rx) (A.pair rx) ∧
    pairFound L C (A.en rx) (A.pair rx) ∧ ReverseCover L C ∧
    (∀ R, (F.optimized R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
    (∀ e ∈ E.credited, CreditEdge C L e) ∧
    (∀ j, ExactDirection (E.paidAdj j) (Z.mass j) (H.portion j)) ∧
    ∃ X : Finset C.Edge, Disjoint X E.credited ∧
      (∀ e ∈ X, CreditEdge C L e) ∧ extra ≤ chargedAmount C L X

theorem add_placement_credit {F X : Finset C.Edge} {extra left room : ℝ}
    (dis : Disjoint X F) (hF : ∀ e ∈ F, CreditEdge C L e) (hX : ∀ e ∈ X, CreditEdge C L e)
    (paidX : extra ≤ chargedAmount C L X)
    (paid : left ≤ room + chargedAmount C L F + extra) :
    (∀ e ∈ X ∪ F, CreditEdge C L e) ∧ left ≤ room + chargedAmount C L (X ∪ F) := by
  refine ⟨fun e he => (mem_union.mp he).elim (hX e) (hF e),?_⟩
  unfold chargedAmount at paid paidX ⊢
  rw [sum_union dis]
  linarith only [paid,paidX]

variable {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w a : Fin L.m → ℝ}
    {rx : RationalData x}

theorem placement_zero (H : (fundedRequests L p q t l w).Selection) (ha : FarDirections L a)
    (ht : HighDirections L t) (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (A : ExtraAttachments L) (hA : A.Valid H) : CreditPlacement rx H a A 0 := by
  intro F
  obtain ⟨C,hadd,hpair,hrev,sub,E,edges,_,dir⟩ := reverse_extra_cover H ha ht hl hw A hA F
  exact ⟨C,hadd,hpair,hrev,sub,E,edges,dir,∅,by simp,by simp,by simp [chargedAmount]⟩

end Reservations.Assembly
#print axioms Reservations.Assembly.placement_zero
#print axioms Reservations.Assembly.add_placement_credit
