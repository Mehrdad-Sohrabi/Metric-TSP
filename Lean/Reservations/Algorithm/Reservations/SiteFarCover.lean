import Reservations.SiteFarPlan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Paid outgoing volumes in the single reverse covering (§12)
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {Z : SiteRequests L} {a : Fin L.m → ℝ}
  {C : ChildTrees D} {rx : RationalData x} {p : Fin L.m → ℝ}
  {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}

namespace SiteRequests.Selection
variable {H : Z.Selection} (ha : H.CompatibleFar a)

theorem far_outgoing (E : (farPlan ha).Placed C) (i : FarIndex a) :
    a i.val ≤ HeadSite.outgoingCredit C L (L.site i.val) (smallerEnd L i.val) := by
  let e : ↥(C.tree (L.site i.val)) := E.pick (.inr i)
  let A := C.adj (L.site i.val) e
  have he : s(A.U,A.V) = s(smallerEnd L i.val,farTarget ha i) := E.realized (.inr i)
  obtain ⟨_,hf,_,h1,hl⟩ := farTarget_spec ha i
  have hb := HeadSite.outgoing_le C L (L.site i.val) (smallerEnd L i.val) ({()} : Finset Unit)
    (fun _ => e) (fun _ => farTarget ha i) (fun _ => a i.val)
    (fun _ _ _ _ _ => Subsingleton.elim _ _) (fun _ _ => (Sym2.eq_iff.mp he).imp_right And.symm)
    (fun _ _ => h1) (fun _ _ => hl) (fun _ _ => hf)
  simpa only [sum_singleton] using hb

theorem far_additional (E : (farPlan ha).Placed C) :
    H.Additional C (farPortion L a) := by
  intro i U hu
  obtain ⟨_,ho,hp,_,hi,_⟩ := H.eligible (originalPlacement ha E) i hu
  by_cases h : U = smallerEnd L i ∧ 0 < a i
  · obtain ⟨rfl',hpos⟩ := h
    subst U
    have h0 := (ha.2 i hpos).1
    have ht : a i ≤ 1 := (farTarget_spec ha ⟨i,hpos⟩).2.2.2.1
    rw [farPortion,ite_eq_left rfl,h0,zero_add]
    exact ⟨hpos.le,far_outgoing ha E ⟨i,hpos⟩,by linarith only [ht,hi]⟩
  have h0 : farPortion L a i U = 0 := by
    rw [farPortion]
    split
    next he => exact le_antisymm (not_lt.mp (fun ht => h ⟨he,ht⟩)) (ha.1 i).1
    rfl
  rw [h0,add_zero]
  exact ⟨le_rfl,hp,by linarith only [ho,hi]⟩

end SiteRequests.Selection

theorem far_compatible (H : (fundedRequests L p q t l w).Selection)
    (ht : HighDirections L t) (hw : WitnessDirections L w) (ha : FarDirections L a) :
    H.CompatibleFar a := by
  refine ⟨ha,fun i hi => ?_⟩
  have h := ((ha i).2.1 hi).1
  have hw0 := (hw i).2 (fun h' => h'.1.2.2 h.2.2.1)
  have ht0 : t i = 0 := by
    rcases (ht i).1 h.1 with hh|⟨v,hv,_⟩
    · exact hh.1
    rw [card_eq_zero.mp h.2.2.2.2] at hv
    exact (notMem_empty _ hv).elim
  exact ⟨H.outgoing_zero i _ ((high_small_pool p q t l w h.1).1.trans ht0) hw0,hw0⟩

theorem reverse_far_cover (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : LargeDirections L rx l)
    (hw : WitnessDirections L w) (F : Grid.Blocks L) :
    ∃ (a : Fin L.m → ℝ) (H : (fundedRequests L p q t l w).Selection) (C : ChildTrees D),
      FarDirections L a ∧ H.Additional C (farPortion L a) ∧
      ReverseCover L C ∧ (∀ R, (F.optimized R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
      (∀ e ∈ E.credited, CreditEdge C L e) ∧
      chargedAmount C L E.credited = atSites L (H.fixed E) ∧
      ∀ j, ExactDirection (E.paidAdj j) ((fundedRequests L p q t l w).mass j) (H.portion j) := by
  obtain ⟨H⟩ := funded_selection full hp hq ht hl hw
  obtain ⟨a,ha⟩ := far_directions L full
  have hh := far_compatible H ht hw ha
  obtain ⟨C,hr,hc,⟨G⟩⟩ := (Selection.farPlan hh).reverse_covering F.optimized
  let E := Selection.originalPlacement hh G
  exact ⟨a,H,C,ha,Selection.far_additional hh G,hr,hc,E,E.credited_valid,
    H.fixed_eq E,H.actual_portion E⟩

end Reservations.Assembly
