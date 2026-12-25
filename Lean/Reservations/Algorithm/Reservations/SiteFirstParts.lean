import Reservations.SiteConnect

/-!
# The pieces of the product plans, with the connectors restored first

Draft lines 5295–5327: "Restore the connectors in their insertion order with the required
contact connectivity, then reverse the ordinary steps." `firstGraph a i` is the product graph
of the choice vector `a` at the realized plan step `i` in that order: the core, every reserved
link, and the links of the ordinary steps restored before `i`.

`first_parts` derives, by induction in the restoration order of the realized plan, that the
members and the principal component of *every* step `i` of the realized plan are joined in
`firstGraph a i`, from the realized plan's own `parts`, given

* `cover`: every removal of the realized plan is ordinary or a site;
* `disp`: the ends of the displaced edge of every active site are joined by the core and the
  reserved links. This is the paper's choice of the displaced edge on the cycle of the
  connector path `A, U, W, B` (Draft lines 5272 and 5288–5289, "the edge displaced by this
  path"); `SiteData` does not record it.

The ends of every realized link are then joined (`preserves_of_endsJoined`):
base and inactive displaced edges are kept, active displaced edges by `disp`, pair links are
the active pair or the reserved link, ordinary links are restored before `i`, and the second
link of an earlier site is rejoined through its pieces (induction) via `keepOn` or `alt`.

Consequences: `first_parts_ordinary` is the `parts` field of the ranked tests with every
connector first (`pos = 0`); `plan_parts_of_first` is the `parts` of the product plan
(`P.restrictParts` over `D.graph a`); `conn_of_first` gives `SiteValidR.conn`; and `loop_of`
gives `SiteValidR.loop` once the reserved anchor links are not loops.

In the interleaved order of `SiteValidR` (`pos = threshold`) an ordinary step restored before
an active site lacks both that site's displaced edge and its reserved link. The realized
before-graphs are forests (`plan.full` is the tree `T`), so a principal component containing
both ends of such a displaced edge is not joined there; `SiteValidR.parts` then fails. The
paper avoids this by restoring the connectors first.
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors
set_option maxHeartbeats 4000000
variable {n M m k : ℕ}

namespace SiteData
variable {P : Plan n M} (D : SiteData P m k)

/-- The product graph at the realized step `i` when every connector is restored first. -/
def firstGraph (a : Fin k → Action) (i : Fin M) : Edges n :=
  D.core a + copies univ (fun l => D.reserved l (a l)) +
    copies (univ.filter fun j : Fin m => D.ord j < i) (fun j => P.a (D.ord j)) +
    copies (univ.filter fun j : Fin m => D.ord j < i) (fun j => P.b (D.ord j))

theorem firstGraph_mono (a : Fin k → Action) {i i' : Fin M} (h : i ≤ i') :
    ∀ f ∈ D.firstGraph a i, f ∈ D.firstGraph a i' := by
  intro f hf
  unfold firstGraph at hf ⊢
  rcases Multiset.mem_add.mp hf with hf|hf
  · rcases Multiset.mem_add.mp hf with hf|hf
    · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hf)))
    · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (mem_copies.mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 h⟩,rfl⟩))))
  · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
    exact Multiset.mem_add.mpr (.inr (mem_copies.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 h⟩,rfl⟩))

theorem coreRes_mem_first {a : Fin k → Action} {i : Fin M} {f : Label n}
    (h : f ∈ D.core a + copies univ (fun l => D.reserved l (a l))) : f ∈ D.firstGraph a i :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h)))

theorem core_mem_first {a : Fin k → Action} {i : Fin M} {f : Label n} (h : f ∈ D.core a) :
    f ∈ D.firstGraph a i :=
  D.coreRes_mem_first (Multiset.mem_add.mpr (.inl h))

theorem start_mem_core {a : Fin k → Action} {f : Label n} (h : f ∈ D.start a) : f ∈ D.core a :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h)))

theorem fixed_mem_core (a : Fin k → Action) (l : Fin k) : D.fixedOf l (a l) ∈ D.core a :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_univ _,rfl⟩))))

theorem reserved_mem_first (a : Fin k → Action) (i : Fin M) (l : Fin k) :
    D.reserved l (a l) ∈ D.firstGraph a i :=
  D.coreRes_mem_first (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_univ _,rfl⟩)))

theorem pair_mem_first (a : Fin k → Action) (i : Fin M) (l : Fin k) :
    P.a (D.site l) ∈ D.firstGraph a i := by
  by_cases h : a l = .on
  · exact D.core_mem_first (Multiset.mem_add.mpr (.inr (mem_copies.mpr
      ⟨l,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)))
  · have hr : D.reserved l (a l) = P.a (D.site l) := by
      cases hl : a l
      · exact absurd hl h
      · rfl
      · rfl
    rw [← hr]
    exact D.reserved_mem_first a i l

theorem displaced_mem_first (a : Fin k → Action) (i : Fin M) {l : Fin k} (h : a l ≠ .on) :
    D.e l ∈ D.firstGraph a i := by
  refine D.core_mem_first (D.start_mem_core (Multiset.mem_add.mpr
    (.inr (Multiset.mem_sum.mpr ⟨l,mem_univ _,?_⟩))))
  cases hl : a l
  · exact absurd hl h
  · simp [offE]
  · simp [offE]

theorem ordinaryA_mem_first (a : Fin k → Action) {i : Fin M} {j : Fin m} (h : D.ord j < i) :
    P.a (D.ord j) ∈ D.firstGraph a i :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (mem_copies.mpr
    ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))))

theorem ordinaryB_mem_first (a : Fin k → Action) {i : Fin M} {j : Fin m} (h : D.ord j < i) :
    P.b (D.ord j) ∈ D.firstGraph a i :=
  Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))

/-- **The pieces of every realized step, connectors first.** By induction in the restoration
order of the realized plan: the realized `parts` transfer once the ends of every realized
link before `i` are joined in `firstGraph a i`. -/
theorem first_parts (a : Fin k → Action)
    (cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j))
    (disp : ∀ l, a l = .on → ∀ u v, D.e l = s(u,v) →
      (support (D.core a + copies univ (fun l => D.reserved l (a l)))).Reachable u v) :
    ∀ i : Fin M, Joined (D.firstGraph a i) (P.U i) ∧ Joined (D.firstGraph a i) (P.W i) ∧
      Joined (D.firstGraph a i) (P.C i) := by
  intro i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have ends : EndsJoined (before P.G P.a P.b i) (D.firstGraph a i) := by
      intro f hf u v huv
      unfold before at hf
      rcases Multiset.mem_add.mp hf with hf|hf
      · rcases Multiset.mem_add.mp hf with hf|hf
        · rw [D.split] at hf
          rcases Multiset.mem_add.mp hf with hf|hf
          · exact reach_of_mem (D.core_mem_first (D.start_mem_core
              (Multiset.mem_add.mpr (.inl hf)))) huv
          · obtain ⟨l,_,rfl⟩ := mem_copies.mp hf
            by_cases hon : a l = .on
            · exact (disp l hon u v huv).mono (SimpleGraph.fromEdgeSet_mono
                (fun e he => D.coreRes_mem_first he))
            · exact reach_of_mem (D.displaced_mem_first a i hon) huv
        · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
          have hji : j < i := mem_Iio.mp hj
          rcases cover j with ⟨o,rfl⟩|⟨l,rfl⟩
          · exact reach_of_mem (D.ordinaryA_mem_first a hji) huv
          · exact reach_of_mem (D.pair_mem_first a i l) huv
      · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
        have hji : j < i := mem_Iio.mp hj
        rcases cover j with ⟨o,rfl⟩|⟨l,rfl⟩
        · exact reach_of_mem (D.ordinaryB_mem_first a hji) huv
        · have hp := ih (D.site l) hji
          have hle := D.firstGraph_mono a hji.le
          have hU := joined_mono hp.1 hle
          have hW := joined_mono hp.2.1 hle
          have hC := joined_mono hp.2.2 hle
          have hfix := D.core_mem_first (i := i) (D.fixed_mem_core a l)
          cases h : a l
          · rw [h] at hfix
            exact reach_through hW hC hfix (D.keepOn_link l) (P.second _) huv
          · rw [h] at hfix
            exact reach_of_mem hfix huv
          · rw [h] at hfix
            have hUW : Joined (D.firstGraph a i) (P.W (D.site l) ∪ P.U (D.site l)) :=
              joined_union_link hW hU (D.pair_mem_first a i l) (by
                obtain ⟨p,hp,q,hq,h⟩ := P.pair (D.site l)
                exact ⟨q,hq,p,hp,h.trans Sym2.eq_swap⟩)
            have lalt : Links (P.W (D.site l) ∪ P.U (D.site l)) (P.C (D.site l))
                (P.alt (D.site l)) := by
              obtain ⟨p,hp,q,hq,h⟩ := P.allowed _ _ (P.cheap (D.site l))
              exact ⟨p,mem_union_right _ hp,q,hq,h⟩
            have lb : Links (P.W (D.site l) ∪ P.U (D.site l)) (P.C (D.site l))
                (P.b (D.site l)) := by
              obtain ⟨p,hp,q,hq,h⟩ := P.second (D.site l)
              exact ⟨p,mem_union_left _ hp,q,hq,h⟩
            exact reach_through hUW hC hfix lalt lb huv
    exact ⟨joined_of_endsJoined (P.parts i).1 ends,joined_of_endsJoined (P.parts i).2.1 ends,
      joined_of_endsJoined (P.parts i).2.2 ends⟩

/-- **`parts` of the ordinary steps with every connector first**: the `parts` field of the
ranked tests at `pos = 0`. -/
theorem first_parts_ordinary (a : Fin k → Action)
    (cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j))
    (disp : ∀ l, a l = .on → ∀ u v, D.e l = s(u,v) →
      (support (D.core a + copies univ (fun l => D.reserved l (a l)))).Reachable u v)
    (j : Fin m) :
    Joined (D.core a + copies univ (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.U (D.ord j)) ∧
    Joined (D.core a + copies univ (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.W (D.ord j)) ∧
    Joined (D.core a + copies univ (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.C (D.ord j)) := by
  have hset : (univ.filter fun j' : Fin m => D.ord j' < D.ord j) = Iio j := by
    ext j'
    simp only [mem_filter,mem_univ,true_and,mem_Iio]
    exact D.mono.lt_iff_lt
  have h := D.first_parts a cover disp (D.ord j)
  unfold firstGraph at h
  rw [hset] at h
  exact h

/-- **The `parts` of the product plan** (`P.restrictParts` with base graph `D.graph a`), from
the connectors-first pieces: this is the form `SiteValidR.plan_parts` supplies, without
`SiteValidR.parts`. -/
theorem plan_parts_of_first (a : Fin k → Action)
    (cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j))
    (disp : ∀ l, a l = .on → ∀ u v, D.e l = s(u,v) →
      (support (D.core a + copies univ (fun l => D.reserved l (a l)))).Reachable u v)
    (j : Fin m) :
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) j)
      (P.U (D.ord j)) ∧
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) j)
      (P.W (D.ord j)) ∧
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) j)
      (P.C (D.ord j)) :=
  D.first_parts_ordinary a cover disp j

/-- **`conn` from the connectors-first pieces**: the full product graph is connected. -/
theorem conn_of_first (a : Fin k → Action)
    (cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j))
    (disp : ∀ l, a l = .on → ∀ u v, D.e l = s(u,v) →
      (support (D.core a + copies univ (fun l => D.reserved l (a l)))).Reachable u v) :
    (support (D.product a)).Connected := by
  have sub : ∀ i : Fin M, ∀ f ∈ D.firstGraph a i, f ∈ D.product a := by
    intro i f hf
    unfold firstGraph at hf
    rcases Multiset.mem_add.mp hf with hf|hf
    · rcases Multiset.mem_add.mp hf with hf|hf
      · rcases Multiset.mem_add.mp hf with hf|hf
        · exact D.mem_product_core hf
        · obtain ⟨l,_,rfl⟩ := mem_copies.mp hf
          exact D.reserved_mem_product a l
      · obtain ⟨j,_,rfl⟩ := mem_copies.mp hf
        exact D.ordinaryA_mem_product a j
    · obtain ⟨j,_,rfl⟩ := mem_copies.mp hf
      exact D.ordinaryB_mem_product a j
  refine D.conn_of_lost a cover ?_ ?_
  · intro l hl u v huv
    have hp := D.first_parts a cover disp (D.site l)
    have hU := joined_mono hp.1 (sub _)
    have hW := joined_mono hp.2.1 (sub _)
    have hC := joined_mono hp.2.2 (sub _)
    cases h : a l
    · exact D.rejoin_on a h hW hC huv
    · exact absurd h hl
    · exact D.rejoin_right a h hU hW hC huv
  · intro l hon u v huv
    exact (disp l hon u v huv).mono (SimpleGraph.fromEdgeSet_mono
      (fun e he => sub (D.site l) e (D.coreRes_mem_first he)))

theorem links_not_diag {X Y : Finset (Fin n)} {f : Label n} (hd : Disjoint X Y)
    (h : Links X Y f) : ¬f.IsDiag := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  rw [Sym2.mk_isDiag_iff]
  rintro rfl
  exact disjoint_left.mp hd hu hv

/-- **`loop` of the product graphs** from the realized plan: base and displaced edges are
realized edges, and every other link of the product graph joins two disjoint sets. Only the
reserved anchor links of active connectors need a hypothesis. -/
theorem loop_of (hres : ∀ l, ¬(D.reserveOn l).IsDiag) (a : Fin k → Action) :
    ∀ f ∈ D.graph a, ¬f.IsDiag := by
  have hG : ∀ f ∈ P.G, ¬f.IsDiag := P.loopless
  rw [D.split] at hG
  have hpair : ∀ l, ¬(P.a (D.site l)).IsDiag := fun l =>
    links_not_diag (P.uv _) (P.pair _)
  intro f hf
  unfold graph core start at hf
  rcases Multiset.mem_add.mp hf with hf|hf
  · rcases Multiset.mem_add.mp hf with hf|hf
    · rcases Multiset.mem_add.mp hf with hf|hf
      · rcases Multiset.mem_add.mp hf with hf|hf
        · exact hG f (Multiset.mem_add.mpr (.inl hf))
        · obtain ⟨l,_,hl⟩ := Multiset.mem_sum.mp hf
          have he : f = D.e l := by
            cases h : a l <;> simp [h,offE] at hl
            · exact hl
            · exact hl
          exact he ▸ hG _ (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_univ _,rfl⟩)))
      · obtain ⟨l,_,rfl⟩ := mem_copies.mp hf
        cases a l
        · exact links_not_diag (P.wc _) (D.keepOn_link l)
        · exact links_not_diag (P.wc _) (P.second _)
        · exact links_not_diag (P.uc _) (P.allowed _ _ (P.cheap _))
    · obtain ⟨l,_,rfl⟩ := mem_copies.mp hf
      exact hpair l
  · obtain ⟨l,_,rfl⟩ := mem_copies.mp hf
    cases a l
    · exact hres l
    · exact hpair l
    · exact hpair l

end SiteData
end Reservations.Incidence.Plan
