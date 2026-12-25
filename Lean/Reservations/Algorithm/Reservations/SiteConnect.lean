import Reservations.SiteFamilyR

/-!
# Connectivity of the product plans from local reconnections

`SiteValidP` and `SiteValidR` ask that the full graph of every product plan be connected
(`conn`). The realized full graph `P.full` is connected, and the product graph of a choice
vector `a` differs from it only at the connector sites:

* an active site loses its displaced edge `e l` and its second link `b`, and gains its kept
  anchor link `keepOn l` and its reserved anchor link;
* a site off on the second side replaces `b` by the repair `alt`;
* a site off on the first side keeps every realized link.

`preserves_of_endsJoined`: a graph preserves the cuts of another as soon as the ends of every
edge of the latter are joined in it. So connectivity transfers once the ends of each lost
link are joined in the product graph (`SiteData.conn_of_lost`). The second links are rejoined
through the members and the principal component of their site, via `keepOn` or `alt`
(`SiteData.rejoin_on`, `rejoin_right`), and the displaced edge of an active site is rejoined
as soon as both its ends reach the site's members (`SiteData.displaced_of_sides`), which is
the paper's choice of the displaced edge on the cycle of the connector path. With these,
`SiteData.conn_of_pieces` reduces `conn` to: every removal is ordinary or a site, the
members and principal component of every non-`offLeft` site are joined in the product
graph, and the displaced edges of active sites reach the members.
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing Attachments Attachments.Connectors
set_option maxHeartbeats 4000000
variable {n M m k : ℕ}

/-- The ends of every edge of `M` are joined in `N`. -/
def EndsJoined (M N : Edges n) : Prop :=
  ∀ e ∈ M, ∀ u v, e = s(u,v) → (support N).Reachable u v

theorem reach_of_mem {N : Edges n} {e : Label n} (he : e ∈ N) {u v : Fin n}
    (h : e = s(u,v)) : (support N).Reachable u v := by
  by_cases huv : u = v
  · subst huv
    exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromEdgeSet_adj _).mpr ⟨h ▸ he,huv⟩)

/-- **Joined ends preserve cuts.** -/
theorem preserves_of_endsJoined {M N : Edges n} (h : EndsJoined M N) : Preserves M N := by
  intro A hN e he hcut
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp hcut
  obtain ⟨walk⟩ := h _ he u v rfl
  obtain ⟨dart,-,h1,h2⟩ := walk.exists_boundary_dart {w | w ∈ A} hu (mem_compl.mp hv)
  exact hN _ dart.adj.1 (mem_cutEdges_iff''.mpr ⟨_,h1,_,mem_compl.mpr h2,rfl⟩)

/-- Joined sets stay joined in any graph that joins the ends of every edge. -/
theorem joined_of_endsJoined {M N : Edges n} {A : Finset (Fin n)} (hA : Joined M A)
    (h : EndsJoined M N) : Joined N A := fun u hu v hv =>
  (preserves_of_endsJoined h).reach (hA u hu v hv)

/-- Two joined sets with a link between them are joined together. -/
theorem joined_union_link {N : Edges n} {U W : Finset (Fin n)} {f : Label n}
    (hU : Joined N U) (hW : Joined N W) (hf : f ∈ N) (hl : Links U W f) :
    Joined N (U ∪ W) := by
  obtain ⟨u₀,hu₀,w₀,hw₀,hfe⟩ := hl
  have bridge : (support N).Reachable u₀ w₀ := reach_of_mem hf hfe
  intro p hp q hq
  rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq
  · exact hU p hp q hq
  · exact ((hU p hp u₀ hu₀).trans bridge).trans (hW w₀ hw₀ q hq)
  · exact ((hW p hp w₀ hw₀).trans bridge.symm).trans (hU u₀ hu₀ q hq)
  · exact hW p hp q hq

namespace SiteData
variable {P : Plan n M} (D : SiteData P m k)

/-- The full graph of the product plan of a choice vector. -/
def product (a : Fin k → Action) : Edges n :=
  D.graph a + copies univ (fun i => P.a (D.ord i)) + copies univ (fun i => P.b (D.ord i))

theorem mem_product_core {a : Fin k → Action} {f : Label n} (h : f ∈ D.core a) :
    f ∈ D.product a :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h)))))

theorem mem_product_start {a : Fin k → Action} {f : Label n} (h : f ∈ D.start a) :
    f ∈ D.product a :=
  D.mem_product_core (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h))))

theorem fixed_mem_product (a : Fin k → Action) (l : Fin k) :
    D.fixedOf l (a l) ∈ D.product a :=
  D.mem_product_core (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
    (.inr (mem_copies.mpr ⟨l,mem_univ _,rfl⟩)))))

theorem reserved_mem_product (a : Fin k → Action) (l : Fin k) :
    D.reserved l (a l) ∈ D.product a :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
    (.inr (mem_copies.mpr ⟨l,mem_univ _,rfl⟩))))))

/-- The pair link of every site is in the product graph: active pair or reserved link. -/
theorem pair_mem_product (a : Fin k → Action) (l : Fin k) :
    P.a (D.site l) ∈ D.product a := by
  by_cases h : a l = .on
  · exact D.mem_product_core (Multiset.mem_add.mpr (.inr (mem_copies.mpr
      ⟨l,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩)))
  · have hr : D.reserved l (a l) = P.a (D.site l) := by
      cases hl : a l
      · exact absurd hl h
      · rfl
      · rfl
    rw [← hr]
    exact D.reserved_mem_product a l

theorem base_mem_product (a : Fin k → Action) {f : Label n} (h : f ∈ D.base) :
    f ∈ D.product a :=
  D.mem_product_start (Multiset.mem_add.mpr (.inl h))

theorem displaced_mem_product (a : Fin k → Action) {l : Fin k} (h : a l ≠ .on) :
    D.e l ∈ D.product a := by
  apply D.mem_product_start
  refine Multiset.mem_add.mpr (.inr (Multiset.mem_sum.mpr ⟨l,mem_univ _,?_⟩))
  cases hl : a l
  · exact absurd hl h
  · simp [offE]
  · simp [offE]

theorem ordinaryA_mem_product (a : Fin k → Action) (i : Fin m) :
    P.a (D.ord i) ∈ D.product a :=
  Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_univ _,rfl⟩))))

theorem ordinaryB_mem_product (a : Fin k → Action) (i : Fin m) :
    P.b (D.ord i) ∈ D.product a :=
  Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_univ _,rfl⟩))

/-- **Connectivity from the lost links.** If every removal is ordinary or a site, the
product graph is connected once the ends of the second link of every site not off on the
first side, and of the displaced edge of every active site, are joined in it. -/
theorem conn_of_lost (a : Fin k → Action)
    (cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j))
    (hb : ∀ l, a l ≠ .offLeft → ∀ u v, P.b (D.site l) = s(u,v) →
      (support (D.product a)).Reachable u v)
    (he : ∀ l, a l = .on → ∀ u v, D.e l = s(u,v) → (support (D.product a)).Reachable u v) :
    (support (D.product a)).Connected := by
  refine (preserves_of_endsJoined (M := P.full) ?_).connected P.connected
  intro f hf u v huv
  unfold Plan.full at hf
  rcases Multiset.mem_add.mp hf with hf|hf
  · rcases Multiset.mem_add.mp hf with hf|hf
    · rw [D.split] at hf
      rcases Multiset.mem_add.mp hf with hf|hf
      · exact reach_of_mem (D.base_mem_product a hf) huv
      · obtain ⟨l,_,rfl⟩ := mem_copies.mp hf
        by_cases hon : a l = .on
        · exact he l hon u v huv
        · exact reach_of_mem (D.displaced_mem_product a hon) huv
    · obtain ⟨j,_,rfl⟩ := mem_copies.mp hf
      rcases cover j with ⟨i,rfl⟩|⟨l,rfl⟩
      · exact reach_of_mem (D.ordinaryA_mem_product a i) huv
      · exact reach_of_mem (D.pair_mem_product a l) huv
  · obtain ⟨j,_,rfl⟩ := mem_copies.mp hf
    rcases cover j with ⟨i,rfl⟩|⟨l,rfl⟩
    · exact reach_of_mem (D.ordinaryB_mem_product a i) huv
    · by_cases hleft : a l = .offLeft
      · have hfix : D.fixedOf l (a l) = P.b (D.site l) := by rw [hleft]; rfl
        exact reach_of_mem (hfix ▸ D.fixed_mem_product a l) huv
      · exact hb l hleft u v huv

/-- Joined ends of a link through two joined sets it joins. -/
theorem reach_through {N : Edges n} {X Y : Finset (Fin n)} {f g : Label n}
    (hX : Joined N X) (hY : Joined N Y) (hg : g ∈ N) (lg : Links X Y g) (lf : Links X Y f)
    {u v : Fin n} (huv : f = s(u,v)) : (support N).Reachable u v := by
  obtain ⟨x,hx,y,hy,rfl⟩ := lf
  obtain ⟨x',hx',y',hy',rfl⟩ := lg
  have mid : (support N).Reachable x' y' := reach_of_mem hg rfl
  have xy : (support N).Reachable x y :=
    ((hX x hx x' hx').trans mid).trans (hY y' hy' y hy)
  rcases Sym2.eq_iff.mp huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact xy
  · exact xy.symm

/-- **The second link of an active site is rejoined through `keepOn`.** -/
theorem rejoin_on (a : Fin k → Action) {l : Fin k} (hon : a l = .on)
    (hW : Joined (D.product a) (P.W (D.site l))) (hC : Joined (D.product a) (P.C (D.site l)))
    {u v : Fin n} (huv : P.b (D.site l) = s(u,v)) : (support (D.product a)).Reachable u v := by
  have hk : D.keepOn l ∈ D.product a := by
    have := D.fixed_mem_product a l
    rwa [hon] at this
  exact reach_through hW hC hk (D.keepOn_link l) (P.second _) huv

/-- **The second link of a site off on the second side is rejoined through the repair.** -/
theorem rejoin_right (a : Fin k → Action) {l : Fin k} (hr : a l = .offRight)
    (hU : Joined (D.product a) (P.U (D.site l))) (hW : Joined (D.product a) (P.W (D.site l)))
    (hC : Joined (D.product a) (P.C (D.site l)))
    {u v : Fin n} (huv : P.b (D.site l) = s(u,v)) : (support (D.product a)).Reachable u v := by
  have halt : P.alt (D.site l) ∈ D.product a := by
    have := D.fixed_mem_product a l
    rwa [hr] at this
  have hUW : Joined (D.product a) (P.W (D.site l) ∪ P.U (D.site l)) :=
    joined_union_link hW hU (D.pair_mem_product a l) (by
      obtain ⟨p,hp,q,hq,h⟩ := P.pair (D.site l)
      exact ⟨q,hq,p,hp,h.trans Sym2.eq_swap⟩)
  have lalt : Links (P.W (D.site l) ∪ P.U (D.site l)) (P.C (D.site l)) (P.alt (D.site l)) := by
    obtain ⟨p,hp,q,hq,h⟩ := P.allowed _ _ (P.cheap (D.site l))
    exact ⟨p,mem_union_right _ hp,q,hq,h⟩
  have lb : Links (P.W (D.site l) ∪ P.U (D.site l)) (P.C (D.site l)) (P.b (D.site l)) := by
    obtain ⟨p,hp,q,hq,h⟩ := P.second (D.site l)
    exact ⟨p,mem_union_left _ hp,q,hq,h⟩
  exact reach_through hUW hC halt lalt lb huv

/-- **The displaced edge of an active site is rejoined** when both its ends reach the
site's members: the pair link joins the two members. -/
theorem displaced_of_sides (a : Fin k → Action) (l : Fin k)
    (hU : Joined (D.product a) (P.U (D.site l))) (hW : Joined (D.product a) (P.W (D.site l)))
    (ends : ∀ u v, D.e l = s(u,v) →
      (∃ p ∈ P.U (D.site l) ∪ P.W (D.site l), (support (D.product a)).Reachable u p) ∧
      (∃ q ∈ P.U (D.site l) ∪ P.W (D.site l), (support (D.product a)).Reachable v q))
    {u v : Fin n} (huv : D.e l = s(u,v)) : (support (D.product a)).Reachable u v := by
  have hUW := joined_union_link hU hW (D.pair_mem_product a l) (P.pair (D.site l))
  obtain ⟨⟨p,hp,hup⟩,⟨q,hq,hvq⟩⟩ := ends u v huv
  exact (hup.trans (hUW p hp q hq)).trans hvq.symm

/-- **`conn` from the pieces of the sites.** Every removal is ordinary or a site; at every
site not off on the first side, its members and principal component are joined in the
product graph; and both ends of the displaced edge of every active site reach its
members. -/
theorem conn_of_pieces (a : Fin k → Action)
    (cover : ∀ j : Fin M, (∃ i, D.ord i = j) ∨ (∃ l, D.site l = j))
    (pieces : ∀ l, a l ≠ .offLeft → Joined (D.product a) (P.U (D.site l)) ∧
      Joined (D.product a) (P.W (D.site l)) ∧ Joined (D.product a) (P.C (D.site l)))
    (ends : ∀ l, a l = .on → ∀ u v, D.e l = s(u,v) →
      (∃ p ∈ P.U (D.site l) ∪ P.W (D.site l), (support (D.product a)).Reachable u p) ∧
      (∃ q ∈ P.U (D.site l) ∪ P.W (D.site l), (support (D.product a)).Reachable v q)) :
    (support (D.graph a + copies univ (fun i => P.a (D.ord i)) +
      copies univ (fun i => P.b (D.ord i)))).Connected := by
  refine D.conn_of_lost a cover ?_ ?_
  · intro l hl u v huv
    have hp := pieces l hl
    cases h : a l
    · exact D.rejoin_on a h hp.2.1 hp.2.2 huv
    · exact absurd h hl
    · exact D.rejoin_right a h hp.1 hp.2.1 hp.2.2 huv
  · intro l hon u v huv
    have hp := pieces l (by rw [hon]; decide)
    exact D.displaced_of_sides a l hp.1 hp.2.1 (ends l hon) huv

end SiteData
end Reservations.Incidence.Plan
