import Reservations.SiteNextPacks
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Choosing an actual displaced edge along a route

If two vertices are in distinct initial classes, and adding a pool of
labels joins them, some pool label has one end reachable from each
vertex without itself. No map selecting a displaced edge is assumed.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T K : Labels (n+1)} {W : Realized L T} {D : SiteData W.plan m k}
variable {i : Fin L.m} {rx : RationalData x}
  {a p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

namespace Route
def component (K : Labels (n+1)) (u : Fin (n+1)) : Piece (n+1) :=
  univ.filter fun v => (support K.val).Reachable u v

variable {E F : Labels (n+1)} {u v : Fin (n+1)} {e : Label (n+1)}

theorem mem_component : v ∈ component E u ↔ (support E.val).Reachable u v := by
  simp [component]

theorem center (E : Labels (n+1)) (v) : v ∈ component E v :=
  mem_component.mpr (.refl v)

theorem joined (E : Labels (n+1)) (v) : Joined E.val (component E v) :=
  fun _ hw _ hz => (mem_component.mp hw).symm.trans (mem_component.mp hz)

theorem sub (le : E ⊆ F) (u) : component E u ⊆ component F u :=
  fun _ h => mem_component.mpr ((mem_component.mp h).mono
    (SimpleGraph.fromEdgeSet_mono (fun _ h => le h)))

theorem leave (h : (support (insert e E).val).Reachable u v)
    (no : ¬ (support E.val).Reachable u v) :
    ∃ a ∈ component E u, ∃ b, e = s(a,b) := by
  obtain ⟨p⟩ := h
  obtain ⟨z,_,ha,hb⟩ := p.exists_boundary_dart (component E u : Set (Fin (n+1)))
    (center E u) (fun h => no (mem_component.mp h))
  rcases mem_insert.mp (show s(z.fst,z.snd) ∈ insert e E from z.adj.1) with hh|hh
  · exact ⟨_,ha,_,hh.symm⟩
  exact (hb (mem_component.mpr ((mem_component.mp ha).trans
    (reach_of_mem (N:=E.val) hh rfl)))).elim

theorem inserted (h : (support (insert e E).val).Reachable u v)
    (no : ¬ (support E.val).Reachable u v) :
    Links (component E u) (component E v) e := by
  obtain ⟨a,ha,b,he⟩ := leave h no
  obtain ⟨c,hc,d,he'⟩ := leave h.symm (fun q => no q.symm)
  rcases Sym2.eq_iff.mp (he.symm.trans he') with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (no ((mem_component.mp ha).trans (mem_component.mp hc).symm)).elim
  exact ⟨_,ha,_,hc,he⟩

theorem choose (h : (support (E ∪ F).val).Reachable u v)
    (no : ¬ (support E.val).Reachable u v) :
    ∃ e ∈ F, Links (component (E ∪ F.erase e) u) (component (E ∪ F.erase e) v) e := by
  induction F using Finset.induction_on with
  | empty => rw [union_empty] at h; exact (no h).elim
  | insert e F he ih =>
    by_cases old : (support (E ∪ F).val).Reachable u v
    · obtain ⟨f,hf,a,ha,b,hb,eq⟩ := ih old
      have le : E ∪ F.erase f ⊆ E ∪ (insert e F).erase f :=
        union_subset_union (Subset.refl _) (erase_subset_erase _ (subset_insert ..))
      exact ⟨f,mem_insert_of_mem hf,a,sub le _ ha,b,sub le _ hb,eq⟩
    rw [union_insert] at h
    refine ⟨e,mem_insert_self ..,?_⟩
    rw [erase_insert he]
    exact inserted h old

end Route
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Route.choose
