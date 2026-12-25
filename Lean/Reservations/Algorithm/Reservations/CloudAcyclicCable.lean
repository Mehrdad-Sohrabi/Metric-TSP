import Reservations.CloudJointBatch
import Reservations.CloudAcyclicReplayed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Realize a cable between the chosen anchor cells of each site.
The cable is a substitute only for proving connectivity and rank.
The graph itself uses the pair link and both anchor links. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 280000
set_option maxRecDepth 3200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T Q : Labels (n+1)} {W : Realized L T}
  {i : Fin L.m} {U V X Y : Piece (n+1)} {e : Label (n+1)}

private theorem finalChild {U} (h : X ∈ L.finalContactsAt i U) :
    d.Cell (L.site i).level X :=
  (L.live_cell (L.final_live (i:=i) (mem_filter.mp h).2)).1

private theorem cable_valid (x : X ∈ L.finalContactsAt i U)
    (y : Y ∈ L.finalContactsAt i V) (ne : X ≠ Y) (r : Links X Y e) :
    e ∈ insideEdges (L.C i) ∧ ∀ j, (L.site j).level = (L.site i).level → e ∉ L.touches j := by
  obtain ⟨u,hu,v,hv,rfl⟩ := r
  constructor
  · refine mem_insideEdges.mpr ⟨?_,?_⟩
    · rw [Sym2.mk_isDiag_iff]
      rintro rfl
      exact disjoint_left.mp ((finalChild x).separate (finalChild y) ne) hu hv
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl|rfl
    · exact mem_biUnion.mpr ⟨X,(mem_filter.mp (L.final_sub _ _ x)).1,hu⟩
    exact mem_biUnion.mpr ⟨Y,(mem_filter.mp (L.final_sub _ _ y)).1,hv⟩
  intro j hj
  have hx := (mem_filter.mp x).2
  have hy := (mem_filter.mp y).2
  have no {Z} (hZ : Z ∈ (L.step j).ends) : s(u,v) ∉ cutEdges Z := by
    by_cases h : L.site j = L.site i
    · rw [← h] at hx hy
      exact L.final_label_misses hx hy hu hv hZ
    have eq := L.separated (i:=j) (l:=i) (.inr (.inl ⟨hj.symm,h⟩))
      (L.final_live hx) (L.final_live hy) hu hv hZ
    rw [mem_cutEdges_pair]
    rintro (⟨a,b⟩|⟨a,b⟩)
    · exact b (eq.mp a)
    exact b (eq.mpr a)
  exact fun h => (mem_union.mp h).elim (no (mem_insert_self ..))
    (no (mem_insert_of_mem (mem_singleton_self _)))

variable (B : Batch W) (full : ∀ R, (L.localPlan R).Full)

private def cord (l : Fin B.sites.card) :=
  s((B.first full l).A.min' (finalChild (B.first full l).final).nonempty,
    (B.second full l).A.min' (finalChild (B.second full l).final).nonempty)

/-- A choice fixed before specifying the active sites or the orientation. -/
def ext (i : Fin L.m) : Label (n+1) :=
  if h : ∃ l, B.pick l = i then
    cord B full h.choose
  else W.plan.a i

theorem ext_min (l : Fin B.sites.card) :
    B.ext full (B.pick l) =
      s((B.first full l).A.min' (finalChild (B.first full l).final).nonempty,
        (B.second full l).A.min' (finalChild (B.second full l).final).nonempty) := by
  have h : ∃ j, B.pick j = B.pick l := ⟨l,rfl⟩
  rw [ext,dite_eq_left h]
  have eq := B.reverse.injective h.choose_spec
  rw [eq]
  rfl

theorem ends (l : Fin B.sites.card) :
    Links (B.first full l).A (B.second full l).A (B.ext full (B.pick l)) := by
  rw [B.ext_min full l]
  exact ⟨_,Finset.min'_mem _ _,_,Finset.min'_mem _ _,rfl⟩

theorem valid_sub (apart : ∀ l, (B.first full l).A ≠ (B.second full l).A)
    {A : Finset (Fin L.m)} (sub : A ⊆ B.sites) : L.CablesValid A (B.ext full) := by
  intro i hi
  have hi' := sub hi
  rw [← B.image] at hi'
  obtain ⟨l,_,rfl⟩ := mem_image.mp hi'
  exact cable_valid (B.first full l).final (B.second full l).final (apart l) (B.ends full l)

theorem valid (apart : ∀ l, (B.first full l).A ≠ (B.second full l).A)
    (a : Fin B.sites.card → Action) : L.CablesValid (B.active a) (B.ext full) :=
  B.valid_sub full apart (B.active_sub a)

theorem lower_joined (hT : Bands.Greedy L.priorityKey T) (h : d.Cell (L.site i).level X) :
    Joined (T ∩ d.F (L.site i).level).val X := by
  intro u hu v hv
  have r := h.reach hu hv
  rw [← hT.prefix_reach _ (L.band_down _)] at r
  exact r

theorem contact_joined (hT : Bands.Greedy L.priorityKey T) (h : X ∈ L.finalContactsAt i U) :
    Joined (T ∩ d.F (L.site i).level).val X :=
  lower_joined hT (finalChild h)

end Reservations.Assembly.Discount.Cutoff.Batch
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.valid
