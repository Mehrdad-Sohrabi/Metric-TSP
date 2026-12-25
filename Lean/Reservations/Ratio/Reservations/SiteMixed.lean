import Reservations.SiteCurrent
import Reservations.SiteClassW

/-!
# Product plans in the paper's restoration order

Draft lines 5325–5327 and 5336–5339: "Restore the connectors in their insertion order with
the required contact connectivity, then reverse the ordinary steps", and a deactivated
connector is restored "in ordinary reverse order". So the ranked tests use
`pos = mixPos a`: `0` for an active connector and `threshold` for a deactivated one, and
`rank = mixRank a`: active connectors in insertion order (`site`), before every deactivated one.

* `SiteData.mix_parts`: the pieces of every realized step are joined in `mixGraph a i`, by
  induction in the realized restoration order, from the realized `parts`, `cover`, and
  `disp`: the ends of an active displaced edge are joined by the connectors restored first
  (`actRes a`). With `mix_parts_ordinary` this is the `parts` of the ranked tests.
* The endpoint sets are the current components of the ends of the reserved link at its
  restoration (`mixA`, `mixB`, Draft line 5272) and the allowed labels are those joining them
  (`mixAllowed`, line 5276). So `joined`, `link` and `allow` hold by construction, and
  `mixAllowed_eq` says when nothing is lost.
* `disp_of_mix`: an active displaced edge between the two current components joined by its
  connector (the edge "displaced by this path", lines 5288–5289; an omitted final edge,
  lines 5295–5299) satisfies `disp`.
* A deactivated connector's site has its pieces joined at its restoration (`inactive_pieces`),
  so the paper's allowance "every label from p to its partner or C₀" (Draft line 5338) is
  kept in full (`allowed_offLeft`, `allowed_offRight`).
* `SiteValidMix` keeps only `cover`, `disp`, `sep` and the locality fields; `cover` follows
  from `m + k = M` (`cover_of_card`). The connectors, causality and the tour are those of
  `SiteValid0`: causality does not depend on the restoration positions.
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 4000000
variable {n M m k : ℕ}

namespace SiteData
variable {P : Plan n M} (D : SiteData P m k)

/-- The paper's restoration position of connector `l` (Draft lines 5325–5327 and 5336–5339):
an active connector is restored first, a deactivated one "in ordinary reverse order", after
the ordinary removals below its site. -/
def mixPos (a : Fin k → Action) (l : Fin k) : ℕ := if a l = .on then 0 else D.threshold l

/-- The rank among connectors at the same position: active connectors in insertion order,
before every deactivated one. -/
def mixRank (a : Fin k → Action) (l : Fin k) : ℕ :=
  if a l = .on then (D.site l).val else M + (D.site l).val

theorem ord_filter (j : Fin m) :
    (univ.filter fun j' : Fin m => D.ord j' < D.ord j) = Iio j := by
  ext j'
  simp only [mem_filter,mem_univ,true_and,mem_Iio]
  exact D.mono.lt_iff_lt

theorem threshold_le_of_site {l l' : Fin k} (h : D.site l' ≤ D.site l) :
    D.threshold l' ≤ D.threshold l := by
  unfold threshold
  exact card_le_card fun j hj =>
    mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 h⟩

/-- The product graph at the realized step `i` in the paper's order: the core, the reserved
links of the active connectors and of the deactivated ones below `i`, and the links of the
ordinary removals below `i`. -/
def mixGraph (a : Fin k → Action) (i : Fin M) : Edges n :=
  D.core a + copies (univ.filter fun l : Fin k => a l = .on ∨ D.site l < i)
    (fun l => D.reserved l (a l)) +
    copies (univ.filter fun j : Fin m => D.ord j < i) (fun j => P.a (D.ord j)) +
    copies (univ.filter fun j : Fin m => D.ord j < i) (fun j => P.b (D.ord j))

theorem mixGraph_mono (a : Fin k → Action) {i i' : Fin M} (h : i ≤ i') :
    ∀ f ∈ D.mixGraph a i, f ∈ D.mixGraph a i' := by
  intro f hf
  unfold mixGraph at hf ⊢
  rcases Multiset.mem_add.mp hf with hf|hf
  · rcases Multiset.mem_add.mp hf with hf|hf
    · rcases Multiset.mem_add.mp hf with hf|hf
      · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
          (Multiset.mem_add.mpr (.inl hf)))))
      · obtain ⟨l,hl,rfl⟩ := mem_copies.mp hf
        have hl' : a l = .on ∨ D.site l < i' :=
          (mem_filter.mp hl).2.elim .inl fun h' => .inr (lt_of_lt_of_le h' h)
        exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
          (.inr (mem_copies.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hl'⟩,rfl⟩))))))
    · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (mem_copies.mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 h⟩,rfl⟩))))
  · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
    exact Multiset.mem_add.mpr (.inr (mem_copies.mpr
      ⟨j,mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 h⟩,rfl⟩))

theorem core_mem_mix {a : Fin k → Action} {i : Fin M} {f : Label n} (h : f ∈ D.core a) :
    f ∈ D.mixGraph a i :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h)))))

theorem reserved_mem_mix (a : Fin k → Action) {i : Fin M} {l : Fin k}
    (h : a l = .on ∨ D.site l < i) : D.reserved l (a l) ∈ D.mixGraph a i :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
    (.inr (mem_copies.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))))))

/-- The graph of the connectors restored first: the core and the reserved links of the active
connectors. -/
def actRes (a : Fin k → Action) : Edges n :=
  D.core a + copies (univ.filter fun l : Fin k => a l = .on) (fun l => D.reserved l (a l))

theorem actRes_sub_mix (a : Fin k → Action) (i : Fin M) :
    ∀ f ∈ D.actRes a, f ∈ D.mixGraph a i := by
  intro f hf
  unfold actRes at hf
  rcases Multiset.mem_add.mp hf with hf|hf
  · exact D.core_mem_mix hf
  · obtain ⟨l,hl,rfl⟩ := mem_copies.mp hf
    exact D.reserved_mem_mix a (.inl (mem_filter.mp hl).2)

theorem actRes_sub_all (a : Fin k → Action) :
    ∀ f ∈ D.actRes a, f ∈ D.core a + copies univ (fun l => D.reserved l (a l)) := by
  intro f hf
  unfold actRes at hf
  rcases Multiset.mem_add.mp hf with hf|hf
  · exact Multiset.mem_add.mpr (.inl hf)
  · obtain ⟨l,_,rfl⟩ := mem_copies.mp hf
    exact Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_univ _,rfl⟩))

theorem pair_mem_mix (a : Fin k → Action) {i : Fin M} {l : Fin k} (h : D.site l < i) :
    P.a (D.site l) ∈ D.mixGraph a i := by
  by_cases hon : a l = .on
  · exact D.core_mem_mix (Multiset.mem_add.mpr (.inr (mem_copies.mpr
      ⟨l,mem_filter.mpr ⟨mem_univ _,hon⟩,rfl⟩)))
  · have hr : D.reserved l (a l) = P.a (D.site l) := by
      cases hl : a l
      · exact absurd hl hon
      · rfl
      · rfl
    rw [← hr]
    exact D.reserved_mem_mix a (.inr h)

theorem ordinaryA_mem_mix (a : Fin k → Action) {i : Fin M} {j : Fin m} (h : D.ord j < i) :
    P.a (D.ord j) ∈ D.mixGraph a i :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (mem_copies.mpr
    ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))))

theorem ordinaryB_mem_mix (a : Fin k → Action) {i : Fin M} {j : Fin m} (h : D.ord j < i) :
    P.b (D.ord j) ∈ D.mixGraph a i :=
  Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))

/-- **The pieces of every realized step in the paper's order**: active connectors first,
deactivated connectors and ordinary removals in reverse removal order. Induction in the
realized restoration order from the realized `parts`. -/
theorem mix_parts (a : Fin k → Action)
    (cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j))
    (disp : ∀ l, a l = .on → ∀ u v, D.e l = s(u,v) → (support (D.actRes a)).Reachable u v) :
    ∀ i : Fin M, Joined (D.mixGraph a i) (P.U i) ∧ Joined (D.mixGraph a i) (P.W i) ∧
      Joined (D.mixGraph a i) (P.C i) := by
  intro i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have ends : EndsJoined (before P.G P.a P.b i) (D.mixGraph a i) := by
      intro f hf u v huv
      unfold before at hf
      rcases Multiset.mem_add.mp hf with hf|hf
      · rcases Multiset.mem_add.mp hf with hf|hf
        · rw [D.split] at hf
          rcases Multiset.mem_add.mp hf with hf|hf
          · exact reach_of_mem (D.core_mem_mix (D.start_mem_core
              (Multiset.mem_add.mpr (.inl hf)))) huv
          · obtain ⟨l,_,rfl⟩ := mem_copies.mp hf
            by_cases hon : a l = .on
            · exact (disp l hon u v huv).mono (SimpleGraph.fromEdgeSet_mono
                (fun e he => D.actRes_sub_mix a i e he))
            · refine reach_of_mem (D.core_mem_mix (D.start_mem_core (Multiset.mem_add.mpr
                (.inr (Multiset.mem_sum.mpr ⟨l,mem_univ _,?_⟩))))) huv
              cases hl : a l
              · exact absurd hl hon
              · simp [offE]
              · simp [offE]
        · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
          have hji : j < i := mem_Iio.mp hj
          rcases cover j with ⟨o,rfl⟩|⟨l,rfl⟩
          · exact reach_of_mem (D.ordinaryA_mem_mix a hji) huv
          · exact reach_of_mem (D.pair_mem_mix a hji) huv
      · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
        have hji : j < i := mem_Iio.mp hj
        rcases cover j with ⟨o,rfl⟩|⟨l,rfl⟩
        · exact reach_of_mem (D.ordinaryB_mem_mix a hji) huv
        · have hp := ih (D.site l) hji
          have hle := D.mixGraph_mono a hji.le
          have hU := joined_mono hp.1 hle
          have hW := joined_mono hp.2.1 hle
          have hC := joined_mono hp.2.2 hle
          have hfix := D.core_mem_mix (i := i) (D.fixed_mem_core a l)
          cases h : a l
          · rw [h] at hfix
            exact reach_through hW hC hfix (D.keepOn_link l) (P.second _) huv
          · rw [h] at hfix
            exact reach_of_mem hfix huv
          · rw [h] at hfix
            have hUW : Joined (D.mixGraph a i) (P.W (D.site l) ∪ P.U (D.site l)) :=
              joined_union_link hW hU (D.pair_mem_mix a hji) (by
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

/-- `parts` of the ordinary removals in the form of the ranked tests at `pos = mixPos a`. -/
theorem mix_parts_ordinary (a : Fin k → Action)
    (cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j))
    (disp : ∀ l, a l = .on → ∀ u v, D.e l = s(u,v) → (support (D.actRes a)).Reachable u v)
    (j : Fin m) :
    Joined (D.core a + copies (univ.filter fun l : Fin k => D.mixPos a l ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.U (D.ord j)) ∧
    Joined (D.core a + copies (univ.filter fun l : Fin k => D.mixPos a l ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.W (D.ord j)) ∧
    Joined (D.core a + copies (univ.filter fun l : Fin k => D.mixPos a l ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.C (D.ord j)) := by
  have sub : ∀ f ∈ D.mixGraph a (D.ord j),
      f ∈ D.core a + copies (univ.filter fun l : Fin k => D.mixPos a l ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)) := by
    intro f hf
    unfold mixGraph at hf
    rw [D.ord_filter j] at hf
    rcases Multiset.mem_add.mp hf with hf|hf
    · rcases Multiset.mem_add.mp hf with hf|hf
      · rcases Multiset.mem_add.mp hf with hf|hf
        · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
            (Multiset.mem_add.mpr (.inl hf)))))
        · obtain ⟨l,hl,rfl⟩ := mem_copies.mp hf
          have hpos : D.mixPos a l ≤ j.val := by
            unfold mixPos
            rcases (mem_filter.mp hl).2 with hon|hlt
            · rw [ite_eq_left hon]
              exact Nat.zero_le _
            · split_ifs
              · exact Nat.zero_le _
              · exact not_lt.mp fun h' =>
                  (lt_asymm hlt) ((D.below_iff l j).mpr h')
          exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
            (.inr (mem_copies.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hpos⟩,rfl⟩))))))
      · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr hf)))
    · exact Multiset.mem_add.mpr (.inr hf)
  obtain ⟨h1,h2,h3⟩ := D.mix_parts a cover disp (D.ord j)
  exact ⟨joined_mono h1 sub,joined_mono h2 sub,joined_mono h3 sub⟩

/-- The graph at the restoration of connector `l` in the paper's order: the ranked graph of
`joined` at `pos = mixPos a`, `rank = mixRank a`. -/
def mixRest (a : Fin k → Action) (l : Fin k) : Edges n :=
  D.core a + copies (rankedBefore (D.mixPos a) (D.mixRank a) l)
    (fun l => D.reserved l (a l)) +
    copies (univ.filter fun j : Fin m => j.val < D.mixPos a l) (fun i => P.a (D.ord i)) +
    copies (univ.filter fun j : Fin m => j.val < D.mixPos a l) (fun i => P.b (D.ord i))

open Classical in
/-- **The current component** of the first end of the reserved link at its restoration
(Draft line 5272). -/
def mixA (a : Fin k → Action) (l : Fin k) : Finset (Fin n) :=
  univ.filter fun w => (support (D.mixRest a l)).Reachable (D.resEnds a l).1 w

open Classical in
/-- **The current component** of the second end of the reserved link at its restoration. -/
def mixB (a : Fin k → Action) (l : Fin k) : Finset (Fin n) :=
  univ.filter fun w => (support (D.mixRest a l)).Reachable (D.resEnds a l).2 w

open Classical in
/-- The allowed labels of the site joining the two current components (Draft line 5276). -/
def mixAllowed (a : Fin k → Action) (l : Fin k) : Finset (Label n) :=
  (D.S l (a l)).filter fun f => Links (D.mixA a l) (D.mixB a l) f

theorem mixA_joined (a : Fin k → Action) (l : Fin k) : Joined (D.mixRest a l) (D.mixA a l) := by
  classical
  intro u hu v hv
  unfold mixA at hu hv
  exact ((mem_filter.mp hu).2.symm).trans (mem_filter.mp hv).2

theorem mixB_joined (a : Fin k → Action) (l : Fin k) : Joined (D.mixRest a l) (D.mixB a l) := by
  classical
  intro u hu v hv
  unfold mixB at hu hv
  exact ((mem_filter.mp hu).2.symm).trans (mem_filter.mp hv).2

theorem link_mix (a : Fin k → Action) (l : Fin k) :
    Links (D.mixA a l) (D.mixB a l) (D.reserved l (a l)) := by
  classical
  refine ⟨(D.resEnds a l).1,?_,(D.resEnds a l).2,?_,D.resEnds_spec a l⟩
  · unfold mixA
    exact mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl _⟩
  · unfold mixB
    exact mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl _⟩

theorem allow_mix (a : Fin k → Action) (l : Fin k) :
    ∀ f ∈ D.mixAllowed a l, Links (D.mixA a l) (D.mixB a l) f := by
  classical
  intro f hf
  unfold mixAllowed at hf
  exact (mem_filter.mp hf).2

/-- With the paper's contact connectivity nothing is lost by the restriction. -/
theorem mixAllowed_eq (a : Fin k → Action) (l : Fin k)
    (h : ∀ f ∈ D.S l (a l), Links (D.mixA a l) (D.mixB a l) f) :
    D.mixAllowed a l = D.S l (a l) := by
  classical
  unfold mixAllowed
  exact filter_true_of_mem h

/-- **Two sets joined at restoration and linked by the reserved link lie in the two current
components**, so every label linking them is kept. -/
theorem links_mix_of_joined (a : Fin k → Action) (l : Fin k) {X Y : Finset (Fin n)}
    (hX : Joined (D.mixRest a l) X) (hY : Joined (D.mixRest a l) Y)
    (hl : Links X Y (D.reserved l (a l))) {f : Label n} (hf : Links X Y f) :
    Links (D.mixA a l) (D.mixB a l) f := by
  classical
  obtain ⟨x,hx,y,hy,hxy⟩ := hl
  obtain ⟨p,hp,q,hq,rfl⟩ := hf
  have he : s((D.resEnds a l).1,(D.resEnds a l).2) = s(x,y) := (D.resEnds_spec a l).symm.trans hxy
  rcases Sym2.eq_iff.mp he with ⟨h1,h2⟩|⟨h1,h2⟩
  · refine ⟨p,?_,q,?_,rfl⟩
    · unfold mixA
      exact mem_filter.mpr ⟨mem_univ _,h1 ▸ hX x hx p hp⟩
    · unfold mixB
      exact mem_filter.mpr ⟨mem_univ _,h2 ▸ hY y hy q hq⟩
  · refine ⟨q,?_,p,?_,Sym2.eq_swap⟩
    · unfold mixA
      exact mem_filter.mpr ⟨mem_univ _,h1 ▸ hY y hy q hq⟩
    · unfold mixB
      exact mem_filter.mpr ⟨mem_univ _,h2 ▸ hX x hx p hp⟩

/-- At an active connector the restoration graph uses only the connectors restored first. -/
theorem mixRest_sub_act (a : Fin k → Action) {l : Fin k} (hon : a l = .on) :
    ∀ f ∈ D.mixRest a l, f ∈ D.actRes a := by
  have h0 : D.mixPos a l = 0 := by unfold mixPos; rw [ite_eq_left hon]
  have hr0 : D.mixRank a l = (D.site l).val := by unfold mixRank; rw [ite_eq_left hon]
  intro f hf
  unfold mixRest at hf
  rw [h0] at hf
  rcases Multiset.mem_add.mp hf with hf|hf
  · rcases Multiset.mem_add.mp hf with hf|hf
    · rcases Multiset.mem_add.mp hf with hf|hf
      · exact Multiset.mem_add.mpr (.inl hf)
      · obtain ⟨l',hl',rfl⟩ := mem_copies.mp hf
        have hlt : toLex (D.mixPos a l',D.mixRank a l') <
            toLex (D.mixPos a l,D.mixRank a l) := (mem_filter.mp hl').2
        rw [h0,hr0] at hlt
        have hon' : a l' = .on := by
          by_contra hoff
          have hrk : D.mixRank a l' = M + (D.site l').val := by
            unfold mixRank; rw [ite_eq_right hoff]
          rcases Prod.Lex.lt_iff.mp hlt with h|⟨_,h⟩
          · exact absurd (show D.mixPos a l' < 0 from h) (Nat.not_lt_zero _)
          · have h' : D.mixRank a l' < (D.site l).val := h
            rw [hrk] at h'
            have := (D.site l).isLt
            omega
        exact Multiset.mem_add.mpr (.inr (mem_copies.mpr
          ⟨l',mem_filter.mpr ⟨mem_univ _,hon'⟩,rfl⟩))
    · obtain ⟨j,hj,_⟩ := mem_copies.mp hf
      exact absurd (mem_filter.mp hj).2 (Nat.not_lt_zero _)
  · obtain ⟨j,hj,_⟩ := mem_copies.mp hf
    exact absurd (mem_filter.mp hj).2 (Nat.not_lt_zero _)

/-- **The displaced edge of an active connector** in the paper's order: an original edge
between the two current components joined by the connector (the edge "displaced by this
path", Draft lines 5288–5289; an omitted final edge, lines 5295–5299) has its ends joined by
the connectors restored first. -/
theorem disp_of_mix (a : Fin k → Action) {l : Fin k} (hon : a l = .on) {u v : Fin n}
    (hu : u ∈ D.mixA a l ∪ D.mixB a l) (hv : v ∈ D.mixA a l ∪ D.mixB a l) :
    (support (D.actRes a)).Reachable u v := by
  have hr : D.reserved l (a l) ∈ D.actRes a :=
    Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hon⟩,rfl⟩))
  exact joined_union_link (joined_mono (D.mixA_joined a l) (D.mixRest_sub_act a hon))
    (joined_mono (D.mixB_joined a l) (D.mixRest_sub_act a hon)) hr (D.link_mix a l) u hu v hv

/-- At a deactivated connector the realized before-graph of its site lies in its restoration
graph: every active connector and every earlier deactivated one is ranked before it. -/
theorem mixGraph_sub_rest (a : Fin k → Action) {l : Fin k} (hoff : a l ≠ .on) :
    ∀ f ∈ D.mixGraph a (D.site l), f ∈ D.mixRest a l := by
  have hp : D.mixPos a l = D.threshold l := by unfold mixPos; rw [ite_eq_right hoff]
  have hr : D.mixRank a l = M + (D.site l).val := by unfold mixRank; rw [ite_eq_right hoff]
  intro f hf
  unfold mixGraph at hf
  unfold mixRest
  rcases Multiset.mem_add.mp hf with hf|hf
  · rcases Multiset.mem_add.mp hf with hf|hf
    · rcases Multiset.mem_add.mp hf with hf|hf
      · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
          (Multiset.mem_add.mpr (.inl hf)))))
      · obtain ⟨l',hl',rfl⟩ := mem_copies.mp hf
        have hkey : toLex (D.mixPos a l',D.mixRank a l') <
            toLex (D.mixPos a l,D.mixRank a l) := by
          rw [hp,hr]
          refine Prod.Lex.toLex_strictMono (Prod.mk_lt_mk_of_le_of_lt ?_ ?_)
          · unfold mixPos
            split_ifs with hon
            · exact Nat.zero_le _
            · rcases (mem_filter.mp hl').2 with h|h
              · exact absurd h hon
              · exact D.threshold_le_of_site h.le
          · unfold mixRank
            split_ifs with hon
            · have := (D.site l').isLt
              omega
            · rcases (mem_filter.mp hl').2 with h|h
              · exact absurd h hon
              · have h' : (D.site l').val < (D.site l).val := h
                omega
        exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
          (.inr (mem_copies.mpr ⟨l',mem_filter.mpr ⟨mem_univ _,hkey⟩,rfl⟩))))))
    · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
      have hj' : j.val < D.mixPos a l := by
        rw [hp]; exact (D.below_iff l j).mp (mem_filter.mp hj).2
      exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (mem_copies.mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,hj'⟩,rfl⟩))))
  · obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
    have hj' : j.val < D.mixPos a l := by
      rw [hp]; exact (D.below_iff l j).mp (mem_filter.mp hj).2
    exact Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj'⟩,rfl⟩))

/-- **The pieces of a deactivated connector's site are joined at its restoration.** -/
theorem inactive_pieces (a : Fin k → Action)
    (cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j))
    (disp : ∀ l, a l = .on → ∀ u v, D.e l = s(u,v) → (support (D.actRes a)).Reachable u v)
    {l : Fin k} (hoff : a l ≠ .on) :
    Joined (D.mixRest a l) (P.U (D.site l)) ∧ Joined (D.mixRest a l) (P.W (D.site l)) ∧
      Joined (D.mixRest a l) (P.C (D.site l)) := by
  obtain ⟨h1,h2,h3⟩ := D.mix_parts a cover disp (D.site l)
  exact ⟨joined_mono h1 (D.mixGraph_sub_rest a hoff),joined_mono h2 (D.mixGraph_sub_rest a hoff),
    joined_mono h3 (D.mixGraph_sub_rest a hoff)⟩

theorem core_mem_rest {a : Fin k → Action} {l : Fin k} {f : Label n} (h : f ∈ D.core a) :
    f ∈ D.mixRest a l :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h)))))

/-- **A connector deactivated on the first side keeps all its allowed labels** (Draft lines
5336–5339): the tested member reserves `UW`, the partner keeps its second link, and every label
from the member to its partner or `C₀` joins the two current components at restoration. -/
theorem allowed_offLeft (a : Fin k → Action)
    (cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j))
    (disp : ∀ l, a l = .on → ∀ u v, D.e l = s(u,v) → (support (D.actRes a)).Reachable u v)
    {l : Fin k} (hl : a l = .offLeft)
    (hS : ∀ f ∈ D.S l (a l), Links (P.U (D.site l)) (P.W (D.site l) ∪ P.C (D.site l)) f) :
    D.mixAllowed a l = D.S l (a l) := by
  have hoff : a l ≠ .on := by rw [hl]; decide
  obtain ⟨hU,hW,hC⟩ := D.inactive_pieces a cover disp hoff
  have hfix := D.fixed_mem_core a l
  rw [hl] at hfix
  have hWC : Joined (D.mixRest a l) (P.W (D.site l) ∪ P.C (D.site l)) :=
    joined_union_link hW hC (D.core_mem_rest hfix) (P.second _)
  have hres : Links (P.U (D.site l)) (P.W (D.site l) ∪ P.C (D.site l)) (D.reserved l (a l)) := by
    rw [hl]
    obtain ⟨p,hp,q,hq,h⟩ := P.pair (D.site l)
    exact ⟨p,hp,q,mem_union_left _ hq,h⟩
  exact D.mixAllowed_eq a l fun f hf => D.links_mix_of_joined a l hU hWC hres (hS f hf)

/-- **A connector deactivated on the second side keeps all its allowed labels**: the partner
is tested, `UW` is reserved, the member keeps the repair `alt` to `C₀`, and every label from
the partner to the member or `C₀` joins the two current components at restoration. -/
theorem allowed_offRight (a : Fin k → Action)
    (cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j))
    (disp : ∀ l, a l = .on → ∀ u v, D.e l = s(u,v) → (support (D.actRes a)).Reachable u v)
    {l : Fin k} (hl : a l = .offRight)
    (hS : ∀ f ∈ D.S l (a l), Links (P.W (D.site l)) (P.U (D.site l) ∪ P.C (D.site l)) f) :
    D.mixAllowed a l = D.S l (a l) := by
  have hoff : a l ≠ .on := by rw [hl]; decide
  obtain ⟨hU,hW,hC⟩ := D.inactive_pieces a cover disp hoff
  have hfix := D.fixed_mem_core a l
  rw [hl] at hfix
  have hUC : Joined (D.mixRest a l) (P.U (D.site l) ∪ P.C (D.site l)) :=
    joined_union_link hU hC (D.core_mem_rest hfix) (P.allowed _ _ (P.cheap _))
  have hres : Links (P.W (D.site l)) (P.U (D.site l) ∪ P.C (D.site l)) (D.reserved l (a l)) := by
    rw [hl]
    obtain ⟨p,hp,q,hq,h⟩ := P.pair (D.site l)
    exact ⟨q,hq,p,mem_union_left _ hp,h.trans Sym2.eq_swap⟩
  exact D.mixAllowed_eq a l fun f hf => D.links_mix_of_joined a l hW hUC hres (hS f hf)

end SiteData

/-- The product plans in the paper's restoration order, with the endpoint sets of the
connectors given by the current components. -/
structure SiteValidMix {P : Plan n M} (D : SiteData P m k) : Prop where
  /-- every removal of the realized plan is ordinary or a site -/
  cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j)
  /-- the ends of an active displaced edge are joined by the connectors restored first -/
  disp : ∀ a l, a l = .on → ∀ u v, D.e l = s(u,v) → (support (D.actRes a)).Reachable u v
  /-- the reserved anchor link of an active connector joins disjoint sets -/
  sep : ∀ l, Disjoint (D.A l .on) (D.B l .on)
  farU : ∀ l, D.e l ∉ cutEdges (P.U (D.site l))
  farW : ∀ l, D.e l ∉ cutEdges (P.W (D.site l))
  later : ∀ i l, i < l → ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
    D.e l ∉ cutEdges X ∧ D.keepOn l ∉ cutEdges X ∧ P.b (D.site l) ∉ cutEdges X ∧
      P.alt (D.site l) ∉ cutEdges X ∧ P.a (D.site l) ∉ cutEdges X
  below : ∀ o i, o < D.site i → ∀ X, (X = P.U (D.site i) ∨ X = P.W (D.site i)) →
    P.a o ∉ cutEdges X ∧ P.b o ∉ cutEdges X
  locality : ∀ l o, ∀ f, (f = D.e l ∨ f = D.keepOn l ∨ f = P.b (D.site l) ∨
    f = P.alt (D.site l) ∨ f = P.a (D.site l)) → f ∈ cutEdges (P.U o) → o ≤ D.site l


namespace SiteValidMix
variable {P : Plan n M} {D : SiteData P m k} (V : SiteValidMix D)

include V in
theorem tests_parts (a : Fin k → Action) (j : Fin m) :
    Joined (D.core a + copies (univ.filter fun l : Fin k => D.mixPos a l ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.U (D.ord j)) ∧
    Joined (D.core a + copies (univ.filter fun l : Fin k => D.mixPos a l ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.W (D.ord j)) ∧
    Joined (D.core a + copies (univ.filter fun l : Fin k => D.mixPos a l ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)))
      (P.C (D.ord j)) :=
  D.mix_parts_ordinary a V.cover (V.disp a) j

include V in
theorem plan_parts (a : Fin k → Action) (j : Fin m) :
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) j)
      (P.U (D.ord j)) ∧
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) j)
      (P.W (D.ord j)) ∧
    Joined (before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) j)
      (P.C (D.ord j)) := by
  have sub : ∀ e ∈ D.core a + copies (univ.filter fun l : Fin k => D.mixPos a l ≤ j.val)
        (fun l => D.reserved l (a l)) +
        copies (Iio j) (fun i => P.a (D.ord i)) + copies (Iio j) (fun i => P.b (D.ord i)),
      e ∈ before (D.graph a) (fun i => P.a (D.ord i)) (fun i => P.b (D.ord i)) j := by
    intro e he
    unfold before SiteData.graph
    rcases Multiset.mem_add.mp he with he|he
    · rcases Multiset.mem_add.mp he with he|he
      · rcases Multiset.mem_add.mp he with he|he
        · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
            (Multiset.mem_add.mpr (.inl he)))))
        · obtain ⟨l,_,rfl⟩ := mem_copies.mp he
          exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
            (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨l,mem_univ _,rfl⟩))))))
      · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr he)))
    · exact Multiset.mem_add.mpr (.inr he)
  obtain ⟨h1,h2,h3⟩ := V.tests_parts a j
  exact ⟨joined_mono h1 sub,joined_mono h2 sub,joined_mono h3 sub⟩

include V in
theorem conn (a : Fin k → Action) :
    (support (D.graph a + copies univ (fun i => P.a (D.ord i)) +
      copies univ (fun i => P.b (D.ord i)))).Connected :=
  D.conn_of_first a V.cover fun l hon u v huv =>
    (V.disp a l hon u v huv).mono (SimpleGraph.fromEdgeSet_mono
      (fun e he => D.actRes_sub_all a e he))

include V in
theorem loop (a : Fin k → Action) : ∀ f ∈ D.graph a, ¬f.IsDiag :=
  D.graph_loopless V.sep a

def plan (a : Fin k → Action) : Plan n m :=
  P.restrictParts D.ord D.mono (D.graph a) (V.plan_parts a) (V.conn a) (V.loop a)

/-- The product plan's connector tests, restored lower sites first, each after the ordinary
removals below it. -/
def tests (a : Fin k → Action) : Ranked (V.plan a) k where
  core := D.core a
  edge := fun l => D.reserved l (a l)
  U := fun l => D.tested l (a l)
  A := fun l => D.mixA a l
  B := fun l => D.mixB a l
  S := fun l => D.mixAllowed a l
  pos := D.mixPos a
  rank := D.mixRank a
  base := rfl
  joined := fun l => ⟨D.mixA_joined a l,D.mixB_joined a l⟩
  parts := V.tests_parts a
  link := fun l => D.link_mix a l
  allow := fun l f hf => D.allow_mix a l f hf


/-- The earlier-aware connectors of each product plan. -/
def orders (a : Fin k → Action) : ConnectorsR (V.tests a) where
  active := activeOf a
  start := D.start a
  pair := D.pair
  fixed := fun l => D.fixedOf l (a l)
  base := rfl
  own := fun i hi => by
    have hon : a i = .on := (mem_filter.mp hi).2
    change P.a (D.site i) ∈ cutEdges (D.tested i (a i))
    rw [hon]
    exact P.across _
  earlierOnly := fun i j _ hne hc => by
    rcases lt_or_gt_of_ne hne with h|h
    · exact h
    · exfalso
      have hm := V.later i j h
      change P.a (D.site j) ∈ cutEdges (D.tested i (a i)) at hc
      cases hi : a i <;> simp [hi,SiteData.tested] at hc
      · exact (hm _ (.inl rfl)).2.2.2.2 hc
      · exact (hm _ (.inl rfl)).2.2.2.2 hc
      · exact (hm _ (.inr rfl)).2.2.2.2 hc
  off := fun i hi => by
    have hne : a i ≠ .on := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    change D.reserved i (a i) = P.a (D.site i)
    cases h : a i
    · exact absurd h hne
    · rfl
    · rfl

/-- The family of product plans with earlier-aware decisions. -/
def family : FamilyR n m k where
  plan := V.plan
  tests := V.tests
  orders := V.orders
  U := fun l => P.U (D.site l)
  V := fun l => P.W (D.site l)
  pairOf := D.pair
  pair_eq := fun _ _ => rfl
  active := fun a i => by
    change i ∈ activeOf a ↔ _
    simp [activeOf]
  sides := fun a i => by
    change D.tested i (a i) = _
    cases a i <;> rfl

theorem family_own : V.family.OwnFixed := by
  intro a i
  change D.fixedOf i (a i) ∉ cutEdges (D.tested i (a i))
  cases a i
  · exact SiteValid.keepOn_misses i
  · exact P.away _
  · exact SiteValid.alt_misses _

include V in
theorem later_zero {i l : Fin k} (h : i < l) (s : Action) {X : Finset (Fin n)}
    (hX : X = P.U (D.site i) ∨ X = P.W (D.site i)) : crossings X (D.Δ l s) = 0 := by
  apply SiteValid.crossings_zero
  intro f hf
  obtain ⟨h1,h2,h3,h4,h5⟩ := V.later i l h X hX
  rcases SiteValid.mem_Δ hf with rfl|rfl|rfl|rfl|rfl <;> assumption

include V in
theorem own_zero (i : Fin k) (s : Action) {X : Finset (Fin n)}
    (hX : X = P.U (D.site i) ∨ X = P.W (D.site i)) :
    (crossings X (D.Δ i s) : ℤ) - (if D.fixedOf i s ∈ cutEdges X then 1 else 0) = 0 := by
  have he : D.e i ∉ cutEdges X := by
    rcases hX with rfl|rfl
    · exact V.farU i
    · exact V.farW i
  have h0 : crossings X (D.offE i s) = 0 := by
    apply SiteValid.crossings_zero
    intro f hf
    cases s <;> simp [SiteData.offE] at hf
    all_goals (rw [hf]; exact he)
  unfold SiteData.Δ
  rw [Connectors.Family.crossings_add,h0,Connectors.Family.crossings_single_ite]
  split_ifs <;> simp

include V in
theorem Γ_zero {i l : Fin k} (hil : i ≤ l) (s : Action) {j : Fin m}
    (hj : D.site i < D.ord j) :
    crossings (P.U (D.ord j)) (SiteValid.Γ (D := D) l s) = 0 := by
  apply SiteValid.crossings_zero
  intro f hf hc
  have hsl : D.site l ≤ D.site i := D.anti.antitone hil
  have key : f = D.e l ∨ f = D.keepOn l ∨ f = P.b (D.site l) ∨ f = P.alt (D.site l) ∨
      f = P.a (D.site l) := by
    unfold SiteValid.Γ at hf
    rcases Multiset.mem_add.mp hf with h|h
    · exact SiteValid.mem_Δ h
    · split_ifs at h
      · rw [Multiset.mem_singleton] at h
        exact .inr (.inr (.inr (.inr h)))
      · simp at h
  have := V.locality l (D.ord j) f key hc
  exact absurd (lt_of_le_of_lt (this.trans hsl) hj) (lt_irrefl _)

theorem stable (a b : Fin k → Action) (i : Fin k) (hab : ∀ j, j < i → a j = b j)
    (X : Finset (Fin n)) (hX : X = P.U (D.site i) ∨ X = P.W (D.site i)) :
    crossings X (copies univ (V.family.KC a)) = crossings X (copies univ (V.family.KC b)) := by
  have low : ∀ j : Fin m, j.val < D.threshold i →
      (V.family.plan a).a j ∉ cutEdges X ∧ (V.family.plan a).b j ∉ cutEdges X := by
    intro j hj
    exact V.below (D.ord j) i ((D.below_iff i j).mpr hj) X hX
  have par : ∀ j : Fin m, D.threshold i ≤ j.val →
      crossings ((V.family.plan a).U j) (V.family.tests a).core % 2 =
        crossings ((V.family.plan a).U j) (V.family.tests b).core % 2 := by
    intro j hj
    have hgt : D.site i < D.ord j := by
      rcases lt_or_gt_of_ne (D.apart j i) with h|h
      · exact absurd ((D.below_iff i j).mp h) (not_lt.mpr hj)
      · exact h
    change crossings (P.U (D.ord j)) (D.core a) % 2 = crossings (P.U (D.ord j)) (D.core b) % 2
    rw [SiteValid.core_eq a,SiteValid.core_eq b,Connectors.Family.crossings_add,
      Connectors.Family.crossings_add,Connectors.Family.crossings_sum,
      Connectors.Family.crossings_sum]
    congr 2
    refine sum_congr rfl fun l _ => ?_
    rcases lt_or_ge l i with h|h
    · rw [hab l h]
    · rw [V.Γ_zero h (a l) hgt,V.Γ_zero h (b l) hgt]
  by_cases hex : ∃ j : Fin m, D.threshold i ≤ j.val
  · obtain ⟨j0,hj0⟩ := hex
    let t : Fin m := ⟨D.threshold i,lt_of_le_of_lt hj0 j0.2⟩
    exact V.family.stable a b X t rfl rfl rfl
      (fun j hj => low j hj) (fun j hj => par j hj)
  · push Not at hex
    have za : ∀ j, V.family.KC a j ∉ cutEdges X := by
      intro j
      rcases causalPairs_mem (V.family.tests a).core (V.family.plan a).a (V.family.plan a).b
        (V.family.plan a).U j with h|h
      · unfold FamilyR.KC
        rw [h]
        exact (low j (hex j)).1
      · unfold FamilyR.KC
        rw [h]
        exact (low j (hex j)).2
    have zb : ∀ j, V.family.KC b j ∉ cutEdges X := by
      intro j
      rcases causalPairs_mem (V.family.tests b).core (V.family.plan b).a (V.family.plan b).b
        (V.family.plan b).U j with h|h
      · unfold FamilyR.KC
        rw [h]
        exact (low j (hex j)).1
      · unfold FamilyR.KC
        rw [h]
        exact (low j (hex j)).2
    rw [SiteValid.crossings_zero (fun f hf => by
        obtain ⟨j,_,rfl⟩ := mem_copies.mp hf
        exact za j),
      SiteValid.crossings_zero (fun f hf => by
        obtain ⟨j,_,rfl⟩ := mem_copies.mp hf
        exact zb j)]

/-- **Causality for `k` earlier-aware connectors**, by the class argument. -/
theorem family_causal : V.family.Causal := by
  apply V.family.causal_of_product D.base D.Δ D.fixedOf (fun a => D.form a) (fun a i => rfl)
  · intro i l h s s' X hX
    rw [V.later_zero h s hX,V.later_zero h s' hX]
  · intro i s s' X hX
    rw [V.own_zero i s hX,V.own_zero i s' hX]
  · intro a b i hab X hX
    exact V.stable a b i hab X hX

def connectorPlan {x d : Vec n} (t : Terms k) (lim : ∀ a i, (V.orders a).Limits x d t i) :
    Grid.ConnectorPlanR x d m k where
  orders := V.family
  past := V.family_causal
  own := V.family_own
  t := t
  valid := lim

/-- **Tour bound of `k` earlier-aware connectors.** -/
theorem tour {c x d : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) (hd : ∀ e, c e ≤ d e) (t : Terms k)
    (lim : ∀ a i, (V.orders a).Limits x d t i) {b : ℝ}
    (hb : ∀ a, (V.orders a).benchmark x d t ≤ b) :
    TourAt c (b + 1/2 - ∑ i, t.gain i) :=
  (V.connectorPlan t lim).tour hn hc hx unit hd hb

end SiteValidMix
end Reservations.Incidence.Plan

namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Incidence Incidence.Plan
open Attachments.Connectors
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {Ps : Schedules d hx} {T : Labels n} (Q : Realized Ps T)

/-- **Realized sites in the paper's restoration order**: the locality fields as in `ofFinalR`,
`cover` from `m + k = Ps.m`; an active displaced edge between the two current components joined
by its connector gives `disp` (`disp_of_mix`). -/
theorem ofFinalMix (D : SiteData Q.plan m k) (hf : ∀ l, FinalLabel (D.site l) (D.e l))
    (hAB : ∀ l, Disjoint (D.A l .on) (D.B l .on)) (hcard : m + k = Ps.m)
    (between : ∀ a l, a l = .on → ∀ u v, D.e l = s(u,v) →
      u ∈ D.mixA a l ∪ D.mixB a l ∧ v ∈ D.mixA a l ∪ D.mixB a l) :
    SiteValidMix D :=
  have he : ∀ l, LiveLabel (D.site l) (D.e l) := fun l => liveLabel_of_final (hf l)
  { cover := D.cover_of_card hcard
    disp := fun a l hon u v huv =>
      D.disp_of_mix a hon (between a l hon u v huv).1 (between a l hon u v huv).2
    sep := hAB
    farU := fun l => Q.final_missesU (hf l)
    farW := fun l => Q.final_missesW (hf l)
    later := by
      intro i l h X hX
      have dec : Ps.DecidedBefore (D.site i) (D.site l) := Ps.decided_of_lt (D.anti h)
      have hXe : X ∈ (Ps.step (D.site i)).ends := by
        rcases hX with rfl|rfl
        · exact Q.U_end _
        · exact Q.W_end _
      have nc : ∀ f, LiveLabel (D.site l) f → f ∉ cutEdges X := by
        rintro f ⟨A,B,hA,hB,u,hu,v,hv,rfl⟩
        exact Ps.not_cross dec hA hB hu hv hXe
      exact ⟨nc _ (Q.site_live D he l _ (.inl rfl)),nc _ (Q.site_live D he l _ (.inr (.inl rfl))),
        nc _ (Q.site_live D he l _ (.inr (.inr (.inl rfl)))),
        nc _ (Q.site_live D he l _ (.inr (.inr (.inr (.inl rfl))))),
        nc _ (Q.site_live D he l _ (.inr (.inr (.inr (.inr rfl)))))⟩
    below := by
      intro o i h X hX
      have hXe : X ∈ (Ps.step (D.site i)).ends := by
        rcases hX with rfl|rfl
        · exact Q.U_end _
        · exact Q.W_end _
      obtain ⟨ha,hb,_⟩ := Q.labels_below h hXe
      exact ⟨ha,hb⟩
    locality := by
      intro l o f hf' hc
      obtain ⟨A,B,hA,hB,u,hu,v,hv,rfl⟩ := Q.site_live D he l f hf'
      exact Ps.crossing_index hA hB hu hv (Q.U_end o) hc }

end Reservations.Bands.Schedules.Realized

namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Incidence Incidence.Plan
open Attachments.Connectors
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {Ps : Schedules d hx} {T : Labels n} (Q : Realized Ps T)

/-- **The paper's bound for a connector deactivated on the first side** (Draft line 5338). In
the paper's order with the current components nothing is lost from the allowance "every label
from p to its partner or `C₀`", so at a site of `ConnectorClass` the forbidden mass of the
ranked test is at most `0.063`. -/
theorem forbidden_offLeft_mix {D : SiteData Q.plan m k} (V : SiteValidMix D)
    (a : Fin k → Action) {l : Fin k} (hl : a l = .offLeft)
    (hS : D.S l .offLeft = Ps.offLabels (D.site l)) (h : Ps.ConnectorClass (D.site l)) :
    (V.tests a).forbidden x l ≤ 0.063 := by
  have hS' : ∀ f ∈ D.S l (a l), Links (Q.plan.U (D.site l))
      (Q.plan.W (D.site l) ∪ Q.plan.C (D.site l)) f := by
    intro f hf
    rw [hl,hS] at hf
    rw [Q.left,Q.right,Q.principal]
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp hf).2
    exact ⟨u,hu,v,hv,rfl⟩
  have heq := D.allowed_offLeft a V.cover (V.disp a) hl hS'
  refine Ranked.forbidden_le (V.tests a) h l ?_ ?_
  · show D.tested l (a l) = (Ps.step (D.site l)).U
    rw [hl]
    show Q.plan.U (D.site l) = _
    rw [Q.left]
    rfl
  · show D.mixAllowed a l = Ps.offLabels (D.site l)
    rw [heq,hl,hS]

/-- **The paper's bound for a connector deactivated on the second side**, at a site of
`ConnectorClassW`. -/
theorem forbidden_offRight_mix {D : SiteData Q.plan m k} (V : SiteValidMix D)
    (a : Fin k → Action) {l : Fin k} (hl : a l = .offRight)
    (hS : D.S l .offRight = Ps.offLabelsW (D.site l))
    (h : Ps.ConnectorClassW (x := x) (D.site l)) :
    (V.tests a).forbidden x l ≤ 0.063 := by
  have hS' : ∀ f ∈ D.S l (a l), Links (Q.plan.W (D.site l))
      (Q.plan.U (D.site l) ∪ Q.plan.C (D.site l)) f := by
    intro f hf
    rw [hl,hS] at hf
    rw [Q.left,Q.right,Q.principal]
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp hf).2
    exact ⟨u,hu,v,hv,rfl⟩
  have heq := D.allowed_offRight a V.cover (V.disp a) hl hS'
  refine Ranked.forbiddenW_le (V.tests a) h l ?_ ?_
  · show D.tested l (a l) = (Ps.step (D.site l)).V
    rw [hl]
    show Q.plan.W (D.site l) = _
    rw [Q.right]
    rfl
  · show D.mixAllowed a l = Ps.offLabelsW (D.site l)
    rw [heq,hl,hS]

end Reservations.Bands.Schedules.Realized
