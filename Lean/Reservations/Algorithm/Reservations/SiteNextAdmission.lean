import Reservations.SiteNextTracks
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# A static admission test for both simultaneous connector prices

Check only the previous-edge graph, with the pair edge and the
partner's anchor link added at the current site. There are no product
graphs, choices, or price assumptions in this geometric test.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 220000
set_option maxRecDepth 3800
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
namespace Selection
variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)

def Passes (B : Selection W) (full : ∀ R, (L.localPlan R).Full) : Prop :=
  ∀ l, (B.family full).Crossing l

theorem routed (pass : B.Passes full) : Routed (B.family full) where
  good := fun l => (B.inc _ (B.mem l)).1
  on := fun _ _ h => ((B.family full).crossing_mixed pass h).2
  left := fun _ => rfl
  right := fun _ => rfl
  mate := fun l => ⟨_,L.final_sub _ _ (B.second full l).final,rfl⟩
  test := fun l => ⟨_,L.final_sub _ _ (B.first full l).final,rfl⟩

theorem valid (pass : B.Passes full) : SiteValidMix (B.family full) := by
  refine W.ofFinalMix (B.family full) (fun l => B.final _ (B.mem l)) ?_ B.card ?_
  · intro l
    have h := W.plan.uc (B.pick l)
    rw [W.left,W.principal] at h
    exact h
  · intro a l on u v eq
    obtain ⟨p,hp,q,hq,h⟩ := ((B.family full).crossing_mixed pass on).1
    rcases Sym2.eq_iff.mp (eq.symm.trans h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨mem_union_left _ hp,mem_union_right _ hq⟩
    · exact ⟨mem_union_right _ hq,mem_union_left _ hp⟩


theorem financed (pass : B.Passes full) :
    increment (B.family full) ≤ offerGain W :=
  offer_ge (B.routed full pass) (B.valid full pass)

end Selection
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Selection.financed
