import RecursiveTSP.Layers

/-!
# A forest proof of the high-link estimate

Fix a threshold t. In the graph of low purchases, remove the attachments
of all sites active at t. The remaining forest R has a component for
each of their endpoint pieces. Its component cuts pay for the excesses
at those endpoints. A low label between components must be assigned to a
pair it touches. If it joins the two endpoints or touches the preferred
endpoint, a cheap attachment of that type must have been purchased.

This avoids storing any numerical estimates at intermediate nodes of a
removal recursion. The component counts, cut credits and per-site
inequalities below are all deduced from the forest and label data.
-/

noncomputable section
namespace RecursiveTSP.Pricing
open Finset TSPGap Price Classical

variable {n m : ℕ} {c x : Sym2 (Fin n) → ℝ} {p : Fin m → Removal}
variable {P : PairGeometry c x p} {t : ℝ}

def PairGeometry.full (P : PairGeometry c x p) : Edges n :=
  P.G + copies univ P.a + copies univ P.b

/-- The graph data at a threshold. `charged` can use the first removal
touching a low label. The proof works even with overlapping charges. -/
structure LowForest (P : PairGeometry c x p) (t : ℝ) where
  R : Finset (Sym2 (Fin n))
  edges : R ⊆ edgeFinset n
  acyclic : (edgeGraph R).IsAcyclic
  u : Fin m → (edgeGraph R).ConnectedComponent
  v : Fin m → (edgeGraph R).ConnectedComponent
  first : ∀ i ∈ active p t, compVerts (u i) = P.U i
  second : ∀ i ∈ active p t, compVerts (v i) = P.V i
  separate : ∀ i ∈ active p t, u i ≠ v i
  distinct : (active p t : Set (Fin m)).PairwiseDisjoint (fun i => {u i, v i} :
    Fin m → Finset (edgeGraph R).ConnectedComponent)
  charged : Fin m → Finset (Sym2 (Fin n))
  cover : low c t ⊆ withinCells R ∪ (active p t).biUnion charged
  touch : ∀ i ∈ active p t, charged i ⊆ cutEdges (P.U i) ∪ cutEdges (P.V i)
  mate : Finset (Fin m)
  preferred : Finset (Fin m)
  attach : Fin m → Sym2 (Fin n)
  uv : ∀ i ∈ active p t, ∀ e ∈ charged i,
    e ∈ cutEdges (P.U i) → e ∈ cutEdges (P.V i) → i ∈ mate
  right : ∀ i ∈ active p t, ∀ e ∈ charged i,
    e ∉ cutEdges (P.U i) → e ∈ cutEdges (P.V i) → i ∈ preferred
  purchased : R.val + copies mate P.a + copies preferred attach ≤
    P.full.filter (fun e => c e < t)

private theorem union_mass (hx : x ∈ subtourLP n) (A B : Finset (Sym2 (Fin n))) :
    (∑ e ∈ A ∪ B, x e) ≤ (∑ e ∈ A, x e) + ∑ e ∈ B, x e := by
  have h : (∑ e ∈ A ∪ B, x e) + (∑ e ∈ A ∩ B, x e) = (∑ e ∈ A, x e) + ∑ e ∈ B, x e := sum_union_inter
  exact le_of_le_of_eq (le_add_of_nonneg_right
    (show 0 ≤ ∑ e ∈ A ∩ B, x e from sum_nonneg fun _ _ => hx.1 _)) h

private theorem many_mass (hx : x ∈ subtourLP n) (A : Finset (Fin m))
    (Q : Fin m → Finset (Sym2 (Fin n))) :
    (∑ e ∈ A.biUnion Q, x e) ≤ ∑ i ∈ A, ∑ e ∈ Q i, x e := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (union_mass hx _ _).trans (add_le_add_right ih _)

private theorem mass_sub (hx : x ∈ subtourLP n)
    {A B : Finset (Sym2 (Fin n))} (h : A ⊆ B) :
    (∑ e ∈ A, x e) ≤ ∑ e ∈ B, x e :=
  sum_le_sum_of_subset_of_nonneg h (fun e _ _ => hx.1 e)

namespace LowForest
variable (L : LowForest P t)

/-- A pair is charged its two distinct endpoint excesses. -/
theorem endpoint_bound (hx : x ∈ subtourLP n) (r : Fin n)
    (he : ∀ i, (p i).e = cutSum x (P.U i) + cutSum x (P.V i) - 4) :
    (∑ e ∈ withinCells L.R, x e) + (∑ i ∈ active p t, (p i).e) / 2 ≤ L.R.card + 1 := by
  let F := fun i => ({L.u i, L.v i} : Finset (edgeGraph L.R).ConnectedComponent)
  let d := fun j : (edgeGraph L.R).ConnectedComponent => cellCharge x r (compVerts j)
  have hsum : (∑ i ∈ active p t, (p i).e) ≤ ∑ j, d j := by
    calc
      _ ≤ ∑ i ∈ active p t, ∑ j ∈ F i, d j := by
        refine sum_le_sum fun i hi => ?_
        rw [he i]
        unfold F d
        rw [sum_pair (L.separate i hi), L.first i hi, L.second i hi]
        unfold cellCharge
        split_ifs <;> linarith
      _ = ∑ j ∈ (active p t).biUnion F, d j := (sum_biUnion L.distinct).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
        cellCharge_nonneg hx r (compVerts_nonempty j)
  have hrank := congrArg (Nat.cast : ℕ → ℝ) (card_add_numComp_of_isAcyclic L.edges L.acyclic)
  rw [Nat.cast_add] at hrank
  unfold d at hsum
  linarith only [hrank, hsum, sum_cellCharge hx r L.R]

/-- At most one unit can be charged to the mate. A low label touching V
but not U is charged against a purchased V attachment. -/
theorem local_bound (hx : x ∈ subtourLP n)
    (he : ∀ i, (p i).e = cutSum x (P.U i) + cutSum x (P.V i) - 4)
    (hz : ∀ i, (p i).z = ∑ e ∈ cutEdges (P.U i) ∩ cutEdges (P.V i), x e)
    (i : Fin m) (hi : i ∈ active p t) :
    (∑ e ∈ L.charged i, x e) ≤
      (p i).e / 2 + ((p i).omega + (p i).rate) +
      (if i ∈ L.mate then 1 else 0) + (if i ∈ L.preferred then 1 else 0) := by
  let A := cutEdges (P.U i)
  let B := cutEdges (P.V i)
  let Z := A ∩ B
  let U := L.charged i ∩ (A \ Z)
  let V := L.charged i ∩ (B \ Z)
  let W := L.charged i ∩ Z
  have hcover : L.charged i ⊆ U ∪ V ∪ W := by
    intro e h
    have he' : e ∈ A ∨ e ∈ B := mem_union.mp (L.touch i hi h)
    simp only [U,V,W,Z,mem_union,mem_inter,mem_sdiff]
    tauto
  have hmass : (∑ e ∈ L.charged i, x e) ≤
      (∑ e ∈ U, x e) + (∑ e ∈ V, x e) + ∑ e ∈ W, x e :=
    (mass_sub hx hcover).trans ((union_mass hx _ _).trans (add_le_add_left (union_mass hx _ _) _))
  have hz1 : (p i).z ≤ 1 := by linarith only [(p i).test, (p i).he, (p i).hb]
  have hZ : (∑ e ∈ Z, x e) = (p i).z := (hz i).symm
  have hU : (∑ e ∈ U, x e) ≤ cutSum x (P.U i) - (p i).z := by
    refine (mass_sub hx (show U ⊆ A \ Z from inter_subset_right)).trans_eq ?_
    rw [sum_sdiff_eq_sub (show Z ⊆ A from inter_subset_left), hZ]
    rfl
  have hW : (∑ e ∈ W, x e) ≤ if i ∈ L.mate then 1 else 0 := by
    split
    · exact (mass_sub hx (show W ⊆ Z from inter_subset_right)).trans (hZ.le.trans hz1)
    · rename_i h
      have h0 : W = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e h'
        obtain ⟨hQ, hAB⟩ := mem_inter.mp h'
        exact h (L.uv i hi e hQ (mem_inter.mp hAB).1 (mem_inter.mp hAB).2)
      simp [h0]
  have hV : (∑ e ∈ V, x e) ≤ cutSum x (P.V i) - (p i).z - 1 +
      (if i ∈ L.preferred then 1 else 0) := by
    split
    · rw [sub_add_cancel]
      refine (mass_sub hx (show V ⊆ B \ Z from inter_subset_right)).trans_eq ?_
      rw [sum_sdiff_eq_sub (show Z ⊆ B from inter_subset_right), hZ]
      rfl
    · rename_i h
      have h0 : V = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e h'
        obtain ⟨hQ, hv⟩ := mem_inter.mp h'
        obtain ⟨hB, hn⟩ := mem_sdiff.mp hv
        exact h (L.right i hi e hQ (fun hA => hn (mem_inter.mpr ⟨hA,hB⟩)) hB)
      have hVne : (P.V i).Nonempty := by
        obtain ⟨_, h', -⟩ := P.linkB i
        exact ⟨_, h'⟩
      have hVpr : P.V i ≠ univ := by
        obtain ⟨u, hu, -⟩ := P.linkA i
        intro he'
        exact disjoint_left.mp (P.uv i) hu (he'.symm ▸ mem_univ u)
      rw [h0, sum_empty]
      linarith only [hx.2.2 _ hVne hVpr, hz1]
  unfold Removal.omega Removal.rate
  linarith only [hU, hV, hW, hmass, he i]

private theorem count_hits (A D : Finset (Fin m)) :
    (∑ i ∈ A, if i ∈ D then (1 : ℝ) else 0) ≤ D.card := by
  rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_le_card (show A ∩ D ⊆ D from inter_subset_right)

/-- Low LP mass is paid for by the forest, the low attachments, a
single unit for the tree rank, and the active sites. -/
theorem low_bound (hx : x ∈ subtourLP n) (r : Fin n)
    (he : ∀ i, (p i).e = cutSum x (P.U i) + cutSum x (P.V i) - 4)
    (hz : ∀ i, (p i).z = ∑ e ∈ cutEdges (P.U i) ∩ cutEdges (P.V i), x e) :
    (∑ e ∈ low c t, x e) ≤
      (L.R.card : ℝ) + L.mate.card + L.preferred.card + 1 +
        ∑ i ∈ active p t, ((p i).omega + (p i).rate) := by
  have h1 := (mass_sub hx L.cover).trans
    ((union_mass hx _ _).trans (add_le_add_right (many_mass hx _ _) _))
  have h2 := sum_le_sum (s := active p t) (L.local_bound hx he hz)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_div] at h2
  linarith only [h1, h2, count_hits (active p t) L.mate,
    count_hits (active p t) L.preferred, L.endpoint_bound hx r he]

include L in
theorem high_bound (hx : x ∈ subtourLP n) (r : Fin n)
    (hsize : Multiset.card P.full + 1 ≤ n)
    (he : ∀ i, (p i).e = cutSum x (P.U i) + cutSum x (P.V i) - 4)
    (hz : ∀ i, (p i).z = ∑ e ∈ cutEdges (P.U i) ∩ cutEdges (P.V i), x e) :
    highCount c P.full t ≤ (∑ e ∈ levelSet c t, x e) +
      ∑ i ∈ active p t, ((p i).omega + (p i).rate) := by
  have hp := Multiset.card_le_card L.purchased
  simp only [copies, Multiset.card_add, Multiset.card_map, ← Finset.card_def] at hp
  have hc := congrArg Multiset.card (Multiset.filter_add_not (fun e => c e < t) P.full)
  simp only [Multiset.card_add, not_lt] at hc
  have hc' : (L.R.card : ℝ) + L.mate.card + L.preferred.card + 1 +
      highCount c P.full t ≤ n := by
    unfold highCount
    exact_mod_cast (by omega :
      L.R.card + L.mate.card + L.preferred.card + 1 +
      Multiset.card (P.full.filter (fun e => t ≤ c e)) ≤ n)
  rw [high_eq, sum_sdiff_eq_sub (low_subset c t), sum_edgeFinset_eq hx]
  linarith only [hc', L.low_bound hx r he hz]

end LowForest

/-- A pair plan certified by concrete forest data, without an assumed
bound on the total cost or on the number of high purchases. -/
structure ForestPlan (c x : Sym2 (Fin n) → ℝ) (p : Fin m → Removal)
    extends PairGeometry c x p where
  size : Multiset.card toPairGeometry.full + 1 ≤ n
  excess : ∀ i, (p i).e = cutSum x (U i) + cutSum x (V i) - 4
  between : ∀ i, (p i).z = ∑ e ∈ cutEdges (U i) ∩ cutEdges (V i), x e
  forest : ∀ t : ℝ, 0 < t → Nonempty (LowForest toPairGeometry t)

def ForestPlan.toPlan (P : ForestPlan c x p) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) : PairPlan c x p where
  toPairGeometry := P.toPairGeometry
  cost_bound := graph_cost_of_high hc _ (fun t ht =>
    (Classical.choice (P.forest t ht)).high_bound hx ⟨0, by omega⟩ P.size P.excess P.between)

theorem ForestPlan.tour (P : ForestPlan c x p) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ 3 / 2 * lpCost c x - ∑ i, (p i).gain :=
  (P.toPlan hn hc hx).tour hn hc hx

end RecursiveTSP.Pricing
