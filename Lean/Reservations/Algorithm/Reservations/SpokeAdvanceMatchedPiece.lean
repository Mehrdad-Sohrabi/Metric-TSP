import Reservations.SiteNextPaths
import Reservations.DeepestVertex
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Picking a terminal component that can be removed before all others.
An arbitrary matching on the retained components can therefore be
realized by distinct displaced edges, with each pair independently
switchable between its connector and the displaced edge. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Matching
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Incidence Incidence.Plan RecursiveTSP.Price.Exposure
open Route
set_option maxHeartbeats 630000
set_option maxRecDepth 6400
variable {n : ℕ} {E F : Labels (n+1)} {u v : Fin (n+1)} {K : Piece (n+1)}
  {e : Label (n+1)} {ι : Type*} [DecidableEq ι] {S : Finset ι}
  {a b : ι → Fin (n+1)}

theorem last_vertex {V : Type*} [DecidableEq V] [Fintype V]
    (G : SimpleGraph V) (N : Finset V) (hn : N.Nonempty) :
    ∃ z ∈ N, ∀ u ∈ N, ∀ v ∈ N, u ≠ z → v ≠ z →
      (remaining G univ).Reachable u v → (remaining G (univ.erase z)).Reachable u v := by
  obtain ⟨r,hr⟩ := hn
  let J := N.filter fun v => (remaining G univ).Reachable r v
  have h : J.Nonempty := ⟨r,mem_filter.mpr ⟨hr,.refl _⟩⟩
  obtain ⟨z,hz,deep⟩ := Deepest.deepest_remaining univ J h (fun _ hv => (mem_filter.mp hv).2)
  obtain ⟨hz,path⟩ := mem_filter.mp hz
  refine ⟨z,hz,?_⟩
  intro u hu v hv nu nv uv
  by_cases ru : (remaining G univ).Reachable r u
  · exact (deep u (mem_filter.mpr ⟨hu,ru⟩) nu).symm.trans
      (deep v (mem_filter.mpr ⟨hv,ru.trans uv⟩) nv)
  obtain ⟨p⟩ := uv
  exact Deepest.reachable_erase p (fun hp => ru (path.trans
    (show (remaining G univ).Reachable u z from ⟨p.takeUntil z hp⟩).symm))

def graph (E F : Labels (n+1)) : SimpleGraph (Piece (n+1)) where
  Adj A B := A ≠ B ∧ ∃ x ∈ A, ∃ y ∈ B,
    component E x = A ∧ component E y = B ∧ s(x,y) ∈ E ∪ F
  symm := by
    constructor
    rintro A B ⟨ne,x,hx,y,hy,ex,ey,h⟩
    exact ⟨ne.symm,y,hy,x,hx,ey,ex,by rw [Sym2.eq_swap]; exact h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem project (h : (support (E ∪ F).val).Reachable u v) :
    (remaining (graph E F) univ).Reachable (component E u) (component E v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .refl _
  | @cons x y z h _ ih =>
    by_cases eq : component E x = component E y
    · rw [eq]; exact ih
    have adj : (remaining (graph E F) univ).Adj (component E x) (component E y) :=
      ⟨⟨eq,x,center _ _,y,center _ _,rfl,rfl,h.1⟩,mem_univ _,mem_univ _⟩
    exact adj.reachable.trans ih

theorem same (h : (support E.val).Reachable u v) : component E u = component E v := by
  ext w
  rw [mem_component,mem_component]
  exact ⟨fun r => h.symm.trans r,fun r => h.trans r⟩

theorem project_back (touch : ∃ x ∈ e, component E x = K)
    (h : (remaining (graph E F) (univ.erase K)).Reachable (component E u) (component E v)) :
    (support (E ∪ F.erase e).val).Reachable u v := by
  have glue {A : Piece (n+1)} (rep : ∃ x, component E x = A) :
      Joined (E ∪ F.erase e).val A := by
    obtain ⟨x,rfl⟩ := rep
    exact joined_mono (Route.joined _ _) (fun _ h => mem_union_left _ h)
  have lift {A B : Piece (n+1)} (h : (remaining (graph E F) (univ.erase K)).Adj A B) :
      ∀ x ∈ A, ∀ y ∈ B, (support (E ∪ F.erase e).val).Reachable x y := by
    obtain ⟨⟨_,p,hp,q,hq,ep,eq,pq⟩,ha,hb⟩ := h
    have ne : s(p,q) ≠ e := by
      rintro rfl
      obtain ⟨w,hw,ew⟩ := touch
      rcases Sym2.mem_iff.mp hw with rfl|rfl
      · exact ne_of_mem_erase ha (ep.symm.trans ew)
      · exact ne_of_mem_erase hb (eq.symm.trans ew)
    have pe : s(p,q) ∈ E ∪ F.erase e :=
      (mem_union.mp pq).elim (mem_union_left _) (fun h => mem_union_right _ (mem_erase.mpr ⟨ne,h⟩))
    intro x hx y hy
    exact (glue ⟨p,ep⟩ x hx p hp).trans
      ((reach_of_mem (N:=(E ∪ F.erase e).val) pe rfl).trans (glue ⟨q,eq⟩ q hq y hy))
  have transport {A B : Piece (n+1)}
      (p : (remaining (graph E F) (univ.erase K)).Walk A B) :
      ∀ x, component E x = A → ∀ y, component E y = B →
        (support (E ∪ F.erase e).val).Reachable x y := by
    induction p with
    | nil =>
      rintro x rfl y hy
      exact glue ⟨x,rfl⟩ _ (center E x) _ (hy ▸ center E y)
    | @cons A B C h _ ih =>
      intro x hx y hy
      obtain ⟨_,_,_,q,hq,_,eq,_⟩ := h.1
      exact (lift h x (hx ▸ center E x) q hq).trans (ih _ eq y hy)
  obtain ⟨p⟩ := h
  exact transport p u rfl v rfl

end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.project_back
