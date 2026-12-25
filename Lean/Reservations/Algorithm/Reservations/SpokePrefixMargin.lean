import Reservations.PairMargins

/-!
# Unused low-rank margin for reached pieces

The pieces in Section 11 are formed after the removals. A cheap spoke to a
removed child prevents closure under the full low graph. The appropriate
forest is therefore the *prefix* of the ordinary tree at the threshold.
The argument here removes the low tree edges inside the selected pieces
before charging the active endpoints. It keeps the entire local difference
between low tree count and internal low LP mass. In particular it does not
assume closure in the graph containing the cheap spokes.

The endpoint charge proof adapts the original `PairPrefix` argument, from
[GST26a] (`GSTmetric`), Mehrdad-Sohrabi/Metric-TSP, Apache-2.0.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {T : Labels n} {t : ℝ}

/-- A piece need only be a union of components of the low prefix. -/
def PrefixClosed (R : Labels n) (K : Piece n) :=
  ∀ a ∈ K, ∀ b, (edgeGraph R).Reachable a b → b ∈ K

/-- Paths starting outside a collection of closed sets do not use the edges
removed inside those sets. -/
theorem prefix_outside {R B : Labels n} {𝒦 : Finset (Piece n)}
    (cl : ∀ K ∈ 𝒦, PrefixClosed R K)
    (inside : ∀ e ∈ B, ∃ K ∈ 𝒦, e ∈ insideEdges K)
    {a b : Fin n} (hr : (edgeGraph R).Reachable a b) (ha : ∀ K ∈ 𝒦, a ∉ K) :
    (edgeGraph (R \ B)).Reachable a b := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | @cons a a' b hadj walk ih =>
    have ha' : ∀ K ∈ 𝒦, a' ∉ K :=
      fun K hK h => ha K hK (cl K hK a' h a hadj.reachable.symm)
    have hnot : s(a,a') ∉ B := by
      intro h
      obtain ⟨K,hK,hE⟩ := inside _ h
      exact ha K hK ((mem_insideEdges.mp hE).2 _ (Sym2.mem_mk_left a a'))
    obtain ⟨h1,h2⟩ := edgeGraph_adj.mp hadj
    exact (edgeGraph_adj.mpr ⟨mem_sdiff.mpr ⟨h1,hnot⟩,h2⟩).reachable.trans (ih ha')

theorem prefix_outside_cell {R B : Labels n} {𝒦 : Finset (Piece n)}
    (cl : ∀ K ∈ 𝒦, PrefixClosed R K)
    (inside : ∀ e ∈ B, ∃ K ∈ 𝒦, e ∈ insideEdges K)
    {A : Piece n} (hA : A.Nonempty) (away : ∀ K ∈ 𝒦, Disjoint A K)
    (h : compVerts ((edgeGraph R).connectedComponentMk hA.choose) = A) :
    compVerts ((edgeGraph (R \ B)).connectedComponentMk hA.choose) = A := by
  ext b
  conv_rhs => rw [← h]
  rw [mem_compVerts, mem_compVerts]
  constructor
  · intro he
    exact SimpleGraph.ConnectedComponent.sound
      ((SimpleGraph.ConnectedComponent.exact he).mono (edgeGraph_mono sdiff_subset))
  · intro he
    apply SimpleGraph.ConnectedComponent.sound
    exact (prefix_outside cl inside (SimpleGraph.ConnectedComponent.exact he.symm)
      (fun K hK => disjoint_left.mp (away K hK) hA.choose_spec)).symm

variable (P : Schedules d hx)

/-- The site endpoints keep their charge even after forest edges have been
removed inside disjoint pieces away from every active endpoint. -/
theorem endpoint_after {B : Labels n} {𝒦 : Finset (Piece n)}
    (hT : Greedy P.priorityKey T) (ht : 0 < t) (r : Fin n)
    (cl : ∀ K ∈ 𝒦, PrefixClosed (T ∩ P.lowPrefix t) K)
    (inside : ∀ e ∈ B, ∃ K ∈ 𝒦, e ∈ insideEdges K)
    (away : ∀ i ∈ P.active t, ∀ K ∈ 𝒦, Disjoint (P.U i ∪ P.V i) K) :
    (∑ e ∈ withinCells ((T ∩ P.lowPrefix t) \ B), x e) +
      (∑ i ∈ P.active t, P.excess i) / 2 ≤ ((T ∩ P.lowPrefix t) \ B).card + 1 := by
  let R := (T ∩ P.lowPrefix t) \ B
  let u := fun i => (edgeGraph R).connectedComponentMk (P.U_cell i).nonempty.choose
  let v := fun i => (edgeGraph R).connectedComponentMk (P.V_cell i).nonempty.choose
  have h₁ (i : Fin P.m) (hi : i ∈ P.active t) : compVerts (u i) = P.U i :=
    prefix_outside_cell cl inside (P.U_cell i).nonempty
      (fun K hK => (away _ hi K hK).mono_left subset_union_left)
      (P.prefix_cell hT ht hi (P.U_cell i) subset_union_left)
  have h₂ (i : Fin P.m) (hi : i ∈ P.active t) : compVerts (v i) = P.V i :=
    prefix_outside_cell cl inside (P.V_cell i).nonempty
      (fun K hK => (away _ hi K hK).mono_left subset_union_right)
      (P.prefix_cell hT ht hi (P.V_cell i) subset_union_right)
  have sub : R ⊆ T := sdiff_subset.trans inter_subset_left
  have edges := sub.trans (subset_edgeFinset_of_isSpanningTree hT.tree)
  have acyclic := isAcyclic_of_subset sub (isAcyclic_edgeGraph_of_isSpanningTree hT.tree)
  have separate (i) (hi : i ∈ P.active t) : u i ≠ v i :=
    fun h => (P.avail i).adj.ne ((h₁ i hi).symm.trans ((congrArg compVerts h).trans (h₂ i hi)))
  let F := fun i => ({u i, v i} : Finset (edgeGraph R).ConnectedComponent)
  let D := fun j : (edgeGraph R).ConnectedComponent => cellCharge x r (compVerts j)
  have hsum : (∑ i ∈ P.active t, P.excess i) ≤ ∑ j, D j := by
    calc
      _ ≤ ∑ i ∈ P.active t, ∑ j ∈ F i, D j := by
        refine sum_le_sum fun i hi => ?_
        rw [excess]
        unfold F D
        rw [sum_pair (separate i hi), h₁ i hi, h₂ i hi]
        unfold cellCharge
        split_ifs <;> linarith
      _ = ∑ j ∈ (P.active t).biUnion F, D j := (sum_biUnion (P.endpoint_disjoint h₁ h₂)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
        cellCharge_nonneg hx r (compVerts_nonempty j)
  have hrank := congrArg (Nat.cast : ℕ → ℝ) (card_add_numComp_of_isAcyclic edges acyclic)
  rw [Nat.cast_add] at hrank
  unfold D at hsum
  change (∑ e ∈ withinCells R, x e) + _ ≤ R.card + (1:ℝ)
  linarith only [hrank, hsum, sum_cellCharge hx r R]

def insideLow (c : Vec n) (t : ℝ) (K : Piece n) := (insideEdges K).filter (fun e => c e < t)

theorem cover_after {B : Labels n} {𝒦 : Finset (Piece n)}
    (hT : Greedy P.priorityKey T) (ht : 0 < t)
    (cl : ∀ K ∈ 𝒦, PrefixClosed (T ∩ P.lowPrefix t) K)
    (inside : ∀ e ∈ B, ∃ K ∈ 𝒦, e ∈ insideEdges K) :
    low c t ⊆ (withinCells ((T ∩ P.lowPrefix t) \ B) ∪ (P.active t).biUnion (P.billing t))
      ∪ 𝒦.biUnion (insideLow c t) := by
  intro e he
  rcases mem_union.mp (P.prefix_cover hT ht he) with h|h
  · induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨C, -, hC⟩ := mem_biUnion.mp h
      obtain ⟨hne, hz⟩ := mem_insideEdges.mp hC
      have h1 := mem_compVerts.mp (hz a (Sym2.mem_mk_left a b))
      have h2 := mem_compVerts.mp (hz b (Sym2.mem_mk_right a b))
      have hr := SimpleGraph.ConnectedComponent.exact (h1.trans h2.symm)
      by_cases hm : ∃ K ∈ 𝒦, a ∈ K
      · obtain ⟨K,hK,ha⟩ := hm
        have hb := cl _ hK _ ha _ hr
        refine mem_union.mpr (.inr (mem_biUnion.mpr ⟨K,hK,mem_filter.mpr
          ⟨mem_insideEdges.mpr ⟨hne,?_⟩,(mem_filter.mp he).2⟩⟩))
        intro z h
        rcases Sym2.mem_iff.mp h with rfl|rfl
        · exact ha
        · exact hb
      push Not at hm
      have reach := prefix_outside cl inside hr hm
      let C' := (edgeGraph ((T ∩ P.lowPrefix t) \ B)).connectedComponentMk a
      refine mem_union.mpr (.inl (mem_union.mpr (.inl (mem_biUnion.mpr
        ⟨C',mem_univ _,mem_insideEdges.mpr ⟨hne,?_⟩⟩))))
      intro z h
      rcases Sym2.mem_iff.mp h with rfl|rfl
      · exact mem_compVerts.mpr rfl
      · exact mem_compVerts.mpr (SimpleGraph.ConnectedComponent.sound reach).symm
  · exact mem_union.mpr (.inl (mem_union.mpr (.inr h)))


section Split

variable {𝒦 : Finset (Piece n)} {O : Piece n → Labels n}

/-- The selected tree edges are available *before* site purchases.
A cheap incident spoke in the billing set does not invalidate these
hypotheses. -/
structure PrefixPieces (T : Labels n) (t : ℝ) (𝒦 : Finset (Piece n))
    (O : Piece n → Labels n) : Prop where
  disj : ∀ K ∈ 𝒦, ∀ K' ∈ 𝒦, K ≠ K' → Disjoint K K'
  closed : ∀ K ∈ 𝒦, PrefixClosed (T ∩ P.lowPrefix t) K
  away : ∀ i ∈ P.active t, ∀ K ∈ 𝒦, Disjoint (P.U i ∪ P.V i) K
  inside : ∀ K ∈ 𝒦, O K ⊆ insideEdges K
  before : ∀ K ∈ 𝒦, (O K).filter (fun e => c e < t) ⊆ T ∩ P.lowPrefix t

/-- Low purchases in the chosen pieces, less their low internal LP mass. -/
def prefixRent (c x : Vec n) (t : ℝ) (𝒦 : Finset (Piece n)) (O : Piece n → Labels n) :=
  ∑ K ∈ 𝒦, ((((O K).filter (fun e => c e < t)).card : ℝ) -
    ∑ e ∈ insideLow c t K, x e)

theorem union_mass_any {α : Type*} (hx : x ∈ subtourLP n) (A : Finset α)
    (Q : α → Labels n) :
    (∑ e ∈ A.biUnion Q, x e) ≤ ∑ i ∈ A, ∑ e ∈ Q i, x e := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (union_mass hx _ _).trans (add_le_add_right ih _)

/-- The retained margin is in addition to the full site corrections.
It is obtained directly from the very same threshold comparison, so the
entire global defect need not be reserved a second time. -/
theorem threshold_pieces (hT : Greedy P.priorityKey T) (ht : 0 < t)
    (H : P.PrefixPieces T t 𝒦 O)
    (charge : Fin P.m → ℝ) (h : ∀ i ∈ P.active t,
      (∑ e ∈ P.billing t i, x e) ≤ (P.bought T t i).card + P.excess i / 2 + charge i) :
    ((T.filter fun e => t ≤ c e).card : ℝ) + prefixRent c x t 𝒦 O ≤
      (∑ e ∈ levelSet c t, x e) + ∑ i ∈ P.active t, charge i := by
  let r := Classical.choice hT.tree.2.2.nonempty
  let lowO := fun K => (O K).filter (fun e => c e < t)
  let B := 𝒦.biUnion lowO
  have sub : B ⊆ T ∩ P.lowPrefix t := biUnion_subset.mpr H.before
  have inside : ∀ e ∈ B, ∃ K ∈ 𝒦, e ∈ insideEdges K := by
    intro e he
    obtain ⟨K,hK,h⟩ := mem_biUnion.mp he
    exact ⟨K,hK,H.inside K hK (mem_filter.mp h).1⟩
  have distinct : (𝒦 : Set (Piece n)).PairwiseDisjoint lowO := by
    intro K hK J hJ hne
    refine disjoint_left.mpr fun e h1 h2 => ?_
    obtain ⟨v,hv⟩ : ∃ v, v ∈ e := by
      induction e using Sym2.ind with
      | h a b => exact ⟨a,Sym2.mem_mk_left a b⟩
    exact disjoint_left.mp (H.disj K hK J hJ hne)
      ((mem_insideEdges.mp (H.inside K hK (mem_filter.mp h1).1)).2 v hv)
      ((mem_insideEdges.mp (H.inside J hJ (mem_filter.mp h2).1)).2 v hv)
  have rent : prefixRent c x t 𝒦 O =
      B.card - ∑ K ∈ 𝒦, ∑ e ∈ insideLow c t K, x e := by
    unfold prefixRent B
    rw [sum_sub_distrib,card_biUnion distinct, Nat.cast_sum]
  have h1 := (mass_sub hx (P.cover_after hT ht H.closed inside)).trans
    ((union_mass hx _ _).trans
      (add_le_add ((union_mass hx _ _).trans (add_le_add_right (many_mass hx _ _) _))
        (union_mass_any hx _ _)))
  have h2 := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← sum_div] at h2
  have h3 := P.endpoint_after hT ht r H.closed inside H.away
  have hp := P.purchased T t
  have hc := card_filter_add_card_filter_not (s := T) (fun e => c e < t)
  have hc : (T.filter fun e => c e < t).card + (T.filter fun e => t ≤ c e).card = T.card := by
    simpa only [not_lt] using hc
  have hs := hT.tree.2.1
  have hn := Fin.pos r
  have hsplit := card_sdiff_add_card_eq_card sub
  have hp' : (((T ∩ P.lowPrefix t) \ B).card : ℝ) + B.card +
      (∑ i ∈ P.active t, ((P.bought T t i).card : ℝ)) + 1 +
      ((T.filter fun e => t ≤ c e).card : ℝ) ≤ n := by
    exact_mod_cast (by linarith only [hc,hs,hn,hp,hsplit,Nat.sub_add_cancel hn] :
      ((T ∩ P.lowPrefix t) \ B).card + B.card +
        (∑ i ∈ P.active t, (P.bought T t i).card) + 1 +
        (T.filter fun e => t ≤ c e).card ≤ n)
  rw [high_eq, sum_sdiff_eq_sub (low_subset c t), sum_edgeFinset_eq hx, rent]
  linarith only [h1,h2,h3,hp']

end Split

namespace Realized
variable {P} (Q : Realized P T)

theorem margin_pieces (hT : Greedy P.priorityKey T) (ht : 0 < t)
    {𝒦 : Finset (Piece n)} {O : Piece n → Labels n} (H : P.PrefixPieces T t 𝒦 O) :
    ((T.filter fun e => t ≤ c e).card : ℝ) + prefixRent c x t 𝒦 O +
      (∑ i ∈ P.active t, Q.ψ t i) ≤
      (∑ e ∈ levelSet c t, x e) + ∑ i ∈ P.active t, Q.charge t i := by
  have h := P.threshold_pieces hT ht H (fun i => Q.charge t i-Q.ψ t i) (by
    intro i _
    unfold ψ
    linarith)
  rw [sum_sub_distrib] at h
  linarith only [h]

end Realized
end Reservations.Bands.Schedules
