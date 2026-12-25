import Reservations.SiteNextPaths
import Reservations.SpokeAdvanceMarker
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! The required monochromaticity holds for minimally connecting edge
sets. This bypasses walk simplification and allows equal edge costs. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Incidence Incidence.Plan Route
set_option maxHeartbeats 680000
set_option maxRecDepth 6400
variable {n : ℕ} {E F G D : Labels (n+1)} {u v a b : Fin (n+1)} {K : Piece (n+1)}
    {e : Label (n+1)} {σ : Fin (n+1) → Prop}


structure Minimal (E F : Labels (n+1)) (u v : Fin (n+1)) : Prop where
  path : (support (E ∪ F).val).Reachable u v
  split : ¬ (support E.val).Reachable u v
  necessary : ∀ e ∈ F, ¬ (support (E ∪ F.erase e).val).Reachable u v

theorem extract (r : (support (E ∪ F).val).Reachable u v)
    (split : ¬(support E.val).Reachable u v) :
    ∃ D ⊆ F, Minimal E D u v := by
  let works := F.powerset.filter fun D => (support (E ∪ D).val).Reachable u v
  have nonempty : works.Nonempty := ⟨F,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),r⟩⟩
  obtain ⟨D,hD,small⟩ := exists_min_image works card nonempty
  obtain ⟨sub,p⟩ := mem_filter.mp hD
  refine ⟨D,mem_powerset.mp sub,p,split,?_⟩
  intro e he new
  have mem : D.erase e ∈ works := mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset ..).trans (mem_powerset.mp sub)),new⟩
  exact (card_erase_lt_of_mem he).not_ge (small _ mem)

def color (K : Piece (n+1)) (σ : Fin (n+1) → Prop) (e : Label (n+1)) : Prop :=
  ∃ u ∈ e, u ∉ K ∧ σ u

structure Partition (E F : Labels (n+1)) (K : Piece (n+1)) (σ : Fin (n+1) → Prop) : Prop where
  joined : Joined E.val K
  closed : ∀ u ∈ K, component E u ⊆ K
  same : ∀ e ∈ E ∪ F, ∀ u ∈ e, u ∉ K → ∀ v ∈ e, v ∉ K → (σ u ↔ σ v)

namespace Partition
variable (P : Partition E F K σ)
include P

theorem compare (he : e ∈ E ∪ F) (hu : u ∈ e) (off : u ∉ K) :
    color K σ e = σ u := by
  apply propext
  constructor
  · rintro ⟨w,hw,away,yes⟩
    exact (P.same e he w hw away u hu off).mp yes
  exact fun h => ⟨u,hu,off,h⟩

theorem travel (sub : G ⊆ E ∪ F) (off : ∀ a ∈ component G u, a ∉ K)
    (r : (support G.val).Reachable u v) : σ u = σ v := by
  obtain ⟨p⟩ := r
  induction p with
  | nil => rfl
  | @cons a b c adj p ih =>
    have avoid : ∀ w ∈ component G b, w ∉ K := fun w hw =>
      off w (mem_component.mpr (adj.reachable.trans (mem_component.mp hw)))
    have same := P.same _ (sub (show s(a,b) ∈ G from adj.1))
      a (Sym2.mem_mk_left _ _) (off a (center _ _))
      b (Sym2.mem_mk_right _ _) (avoid b (center _ _))
    exact (propext same).trans (ih avoid)

theorem terminal (sub : D ⊆ F) (p : Minimal E D u v) (he : e ∈ D) :
    (u ∉ K ∧ color K σ e = σ u) ∨ (v ∉ K ∧ color K σ e = σ v) := by
  let G := E ∪ D.erase e
  have subG : G ⊆ E ∪ F :=
    union_subset_union (Subset.refl _) ((erase_subset ..).trans sub)
  have need := p.necessary e he
  have path : (support (insert e G).val).Reachable u v := by
    dsimp only [G]
    rw [←union_insert,insert_erase he]
    exact p.path
  obtain ⟨a,ha,b,hb,eq⟩ := Route.inserted path need
  have edge : e ∈ E ∪ F := mem_union_right _ (sub he)
  by_cases away : ∀ w ∈ component G u, w ∉ K
  · have ha' : a ∈ e := eq.symm ▸ Sym2.mem_mk_left a b
    exact .inl ⟨away _ (center _ _),(P.compare edge ha' (away _ ha)).trans
      (P.travel subG away (mem_component.mp ha)).symm⟩
  push Not at away
  obtain ⟨w,hw,yes⟩ := away
  have other : ∀ z ∈ component G v, z ∉ K := by
    intro z hz inK
    have subE : E ⊆ G := subset_union_left
    have joined := joined_mono P.joined (show ∀ f ∈ E.val, f ∈ G.val from fun _ hm => subE hm)
    exact need ((mem_component.mp hw).trans ((joined w yes z inK).trans (mem_component.mp hz).symm))
  have hb' : b ∈ e := eq.symm ▸ Sym2.mem_mk_right a b
  exact .inr ⟨other _ (center _ _),(P.compare edge hb' (other _ hb)).trans
    (P.travel subG other (mem_component.mp hb)).symm⟩

theorem monochrome (sub : D ⊆ F) (p : Minimal E D u v)
    (agree : u ∉ K → v ∉ K → σ u = σ v) :
    ∀ e ∈ D, ∀ f ∈ D, color K σ e = color K σ f := by
  intro e he f hf
  rcases P.terminal sub p he with ⟨hu,a⟩|⟨hv,a⟩ <;>
    rcases P.terminal sub p hf with ⟨hu',b⟩|⟨hv',b⟩
  · exact a.trans b.symm
  · exact a.trans ((agree hu hv').trans b.symm)
  · exact a.trans ((agree hu' hv).symm.trans b.symm)
  exact a.trans b.symm

theorem boundary (sub : D ⊆ F) (r : (support (E ∪ D).val).Reachable u v)
    (apart : ¬ (support E.val).Reachable u v) (hu : u ∉ K) :
    ∃ e ∈ D, color K σ e = σ u := by
  obtain ⟨p⟩ := r
  obtain ⟨e,_,a,b⟩ := p.exists_boundary_dart (component E u : Set (Fin (n+1)))
    (center E u) (fun h => apart (mem_component.mp h))
  have mem : s(e.fst,e.snd) ∈ E ∪ D := e.adj.1
  have d : s(e.fst,e.snd) ∈ D := by
    rcases mem_union.mp mem with t|t
    · exact (b (mem_component.mpr ((mem_component.mp a).trans
        (reach_of_mem (N:=E.val) t rfl)))).elim
    exact t
  have off : ∀ w ∈ component E u, w ∉ K :=
    fun w hw hin => hu (P.closed w hin (mem_component.mpr (mem_component.mp hw).symm))
  exact ⟨_,d,(P.compare (mem_union_right _ (sub d)) (Sym2.mem_mk_left ..) (off _ a)).trans
    (P.travel (G:=E) subset_union_left off (mem_component.mp a)).symm⟩

theorem contrast (sub : D ⊆ F) (p : Minimal E D u v)
    (hu : u ∉ K) (hv : v ∉ K) (ne : σ u ≠ σ v) :
    ∃ e ∈ D, ∃ f ∈ D, color K σ e ≠ color K σ f := by
  obtain ⟨e,he,eq⟩ := P.boundary sub p.path p.split hu
  obtain ⟨f,hf,h⟩ := P.boundary sub p.path.symm (fun x => p.split x.symm) hv
  exact ⟨e,he,f,hf,fun a => ne (eq.symm.trans (a.trans h))⟩

end Partition
end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Partition.monochrome
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Partition.contrast
