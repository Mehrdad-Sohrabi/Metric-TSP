import Reservations.PathTerminalAccount

/-!
# Section 6.1, interval neighbours of the removal witnesses

A witness list records just the selected witnesses. In particular, a singleton can
be witnessed at different steps. The private cyclic witnesses are constructed
below from the last exposure. The same accounting accepts other witnesses
satisfying the uniqueness and nonexposure tests.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {s : Step n} {U V : Piece n}

/-- Witnesses are final. At a step there is a unique interval neighbour of
the pair in the newly created component of each witness. -/
structure SiteWitnesses (q : Schedule R R.children) where
  chosen : Step n → Finset (Piece n)
  valid : ∀ s ∈ q.steps, ∀ U ∈ chosen s, q.ExposureAt s U
  unprotected : ∀ s ∈ q.steps, ∀ U ∈ chosen s, ¬ ∃ a, q.Safe U a

variable (q)
def cyclicWitnesses : SiteWitnesses q where
  chosen s := (q.witnesses s).filter q.isolatedByRemoval
  valid _ _ _ hu := q.witnesses_mem.mp (mem_filter.mp hu).1
  unprotected _ _ _ hu := (mem_filter.mp hu).2.2

theorem cyclicWitnesses_cover (h : q.isolatedByRemoval U) :
    ∃ s ∈ q.steps, U ∈ q.cyclicWitnesses.chosen s := by
  obtain ⟨s,hs,hw⟩ := q.witness_found h
  exact ⟨s,hs,mem_filter.mpr ⟨q.witnesses_mem.mpr hw,h⟩⟩

/-- The interval mass to final children outside the principal component,
denoted by r_i^{sec} in Section 4. -/
def outsidePrincipal (s : Step n) := ∑ U ∈ q.final \ s.C, R.load s U

theorem outsidePrincipal_nn (hx : x ∈ subtourLP n) (s) : 0 ≤ q.outsidePrincipal s :=
  sum_nonneg fun _ _ => R.load_nn hx _ _

theorem outsidePrincipal_le (hx : x ∈ subtourLP n) (s) : q.outsidePrincipal s ≤ q.finalMass s :=
  sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => R.load_nn hx _ _

variable {q}
namespace SiteWitnesses
variable (W : SiteWitnesses q)

/-- Nonprincipal components with witnesses and those contacted by ordinary
children. The latter set includes every component whose chosen attachment
reaches an ordinary child. -/
def occupied (s : Step n) :=
  (W.chosen s \ s.C).image (cluster R.graph s.rest)

def ordinarySides (q : Schedule R R.children) (s : Step n) :=
  (s.sides R).filter fun D => ∃ U ∈ D, U ∈ q.ordinary ∧ ∃ V ∈ s.ends, R.graph.Adj V U

def freeSides (s : Step n) := s.sides R \ W.occupied s

theorem occupied_sub (hs : s ∈ q.steps) : W.occupied s ⊆ s.sides R := by
  refine Subset.trans (image_mono _ (sdiff_subset_sdiff ?_ (Subset.refl s.C))) (q.secondary_image hs)
  exact fun U hu => q.witnesses_mem.mpr (W.valid s hs U hu)

theorem occupied_card (hs : s ∈ q.steps) :
    (W.occupied s).card = (W.chosen s \ s.C).card := by
  apply card_image_iff.mpr
  intro U hu V hv
  exact q.witnesses_injective hs (q.witnesses_mem.mpr (W.valid s hs U (mem_sdiff.mp hu).1))
    (q.witnesses_mem.mpr (W.valid s hs V (mem_sdiff.mp hv).1))

theorem contact_at_occupied (hs : s ∈ q.steps) {D : Finset (Piece n)} (hd : D ∈ W.occupied s)
    (hu : U ∈ D) (hv : V ∈ s.ends) (he : R.graph.Adj V U) :
    U ∈ W.chosen s \ s.C := by
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hd
  have hw := W.valid s hs A (mem_sdiff.mp ha).1
  rwa [hw.only U hu V hv he]

theorem excluded (hs : s ∈ q.steps) {D : Finset (Piece n)} (hd : D ∈ s.sides R)
    (hu : U ∈ D) (hv : V ∈ s.ends) (he : R.graph.Adj V U)
    (h : U ∉ q.final ∨ ∃ a, q.Safe U a) : D ∈ W.freeSides s := by
  refine mem_sdiff.mpr ⟨hd,fun ho => ?_⟩
  have ht := (mem_sdiff.mp (W.contact_at_occupied hs ho hu hv he)).1
  exact h.elim (fun hn => hn (W.valid s hs U ht).inFinal) (W.unprotected s hs U ht)

theorem ordinary_free (hs : s ∈ q.steps) : ordinarySides q s ⊆ W.freeSides s := by
  intro D hd
  obtain ⟨hd,U,hu,ho,V,hv,he⟩ := mem_filter.mp hd
  exact W.excluded hs hd hu hv he (.inr (mem_filter.mp (mem_filter.mp ho).1).2.2.2.1)

theorem occupied_free_count (hs : s ∈ q.steps) :
    (W.chosen s \ s.C).card + (W.freeSides s).card ≤ s.increase R := by
  rw [← W.occupied_card hs,freeSides,card_sdiff_of_subset (W.occupied_sub hs),
    Nat.add_sub_of_le (card_le_card (W.occupied_sub hs))]
  exact (q.selected s hs).toAvailable.side_count

theorem load_supported (hs : s ∈ q.steps) (h : W.freeSides s = ∅)
    (hu : U ∈ q.final \ s.C) (hn : U ∉ W.chosen s \ s.C) :
    R.load s U = 0 := by
  have hr := q.after s hs (mem_sdiff.mp hu).1
  have no (V) (hv : V ∈ s.ends) : ¬ R.graph.Adj V U := by
    intro he
    have hh := cluster_self R.graph hr
    have hd : cluster R.graph s.rest U ∈ s.sides R := Step.side_iff.mpr
      ⟨fun eq => (mem_sdiff.mp hu).2 (eq ▸ hh),mem_image_of_mem _ hr,V,hv,U,hh,he⟩
    have ho : cluster R.graph s.rest U ∈ W.occupied s := by
      by_contra hn'
      exact notMem_empty _ (h ▸ (show _ ∈ W.freeSides s from mem_sdiff.mpr ⟨hd,hn'⟩))
    exact hn (W.contact_at_occupied hs ho hh hv he)
  rw [load,R.link_zero (no s.U (mem_insert_self _ _)),R.link_zero
    (no s.V (mem_insert_of_mem (mem_singleton_self _))),zero_add]

theorem supported_sum (hs : s ∈ q.steps) (h : W.freeSides s = ∅) :
    q.outsidePrincipal s = ∑ U ∈ W.chosen s \ s.C, R.load s U := by
  symm
  refine sum_subset (sdiff_subset_sdiff ?_ (Subset.refl s.C)) ?_
  · exact fun U hu => (W.valid s hs U hu).inFinal
  exact fun _ hu hn => W.load_supported hs h hu hn

end SiteWitnesses
end Reservations.Bands.Region.Schedule
