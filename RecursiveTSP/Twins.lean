/-
Copyright (c) 2026 Troy Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Troy Lee
Modified here to pass the equal-incidence property of the split to the rooted theorem.
The final reduction proof is adapted from TSPGap/Split.lean.
-/
import TSPGap.Split
import RecursiveTSP.Geometry

namespace RecursiveTSP
open TSPGap Finset
variable {n : ℕ}

def Twin (x : Sym2 (Fin n) → ℝ) (r : RootEdge n) : Prop :=
  ∀ i, i ≠ r.u₀ → i ≠ r.v₀ → x s(i,r.u₀) = x s(i,r.v₀)

theorem split_twin (x : Sym2 (Fin n) → ℝ) (p : Fin n) :
    Twin (splitPoint x p) (splitRoot p) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact fun _ h => (h rfl).elim
  · intro h _
    have hj : j ≠ p := fun e => h (congrArg Fin.castSucc e)
    change splitPoint x p s(j.castSucc,p.castSucc) = splitPoint x p s(j.castSucc,Fin.last n)
    rw [splitPoint_castSucc_castSucc _ _ _ _ hj, splitPoint_castSucc_last _ _ _ hj,
      ite_eq_left (Or.inr rfl)]

open Classical in
/-- **The root-edge reduction** (KKO22 §2.1).  Splitting an arbitrary vertex
into two copies joined by a zero-cost edge of LP value one turns any instance
into a rooted one, and a tour of the split instance maps back through the
merge map — where `Tour.lean` shortcuts it without raising the cost.

Diagonal values of `c` and `x` are normalized away first: they enter neither
`lpCost` nor the cost of a walk, and the split needs them to vanish (the new
edge inherits `c s(p,p)`). -/
theorem gap_of_twin_gap {r : ℝ}
    (H : ∀ (m : ℕ), 3 ≤ m → ∀ c' : Sym2 (Fin m) → ℝ, IsMetric c' →
      ∀ x' : Sym2 (Fin m) → ℝ, x' ∈ subtourLP m → ∀ e₀ : RootEdge m,
        x' e₀.edge = 1 → c' e₀.edge = 0 → Twin x' e₀ →
        ∃ (v : Fin m) (w : (⊤ : SimpleGraph (Fin m)).Walk v v),
          w.IsHamiltonianCycle ∧ tourCost c' w ≤ r * lpCost c' x')
    (hn : 3 ≤ n) {c : Sym2 (Fin n) → ℝ} (hc : IsMetric c)
    {x : Sym2 (Fin n) → ℝ} (hx : x ∈ subtourLP n) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ r * lpCost c x := by
  classical
  -- normalize the diagonal, which changes nothing observable
  set c₀ : Sym2 (Fin n) → ℝ := fun e => if e.IsDiag then 0 else c e with hc₀def
  set x₀ : Sym2 (Fin n) → ℝ := fun e => if e.IsDiag then 0 else x e with hx₀def
  have hc₀diag : ∀ v : Fin n, c₀ s(v, v) = 0 := by
    intro v; rw [hc₀def]; simp
  have hx₀diag : ∀ v : Fin n, x₀ s(v, v) = 0 := by
    intro v; rw [hx₀def]; simp
  have hcoff : ∀ e : Sym2 (Fin n), ¬ e.IsDiag → c₀ e = c e := by
    intro e he; rw [hc₀def]; simp [he]
  have hxoff : ∀ e : Sym2 (Fin n), ¬ e.IsDiag → x₀ e = x e := by
    intro e he; rw [hx₀def]; simp [he]
  have hc₀nn : ∀ e, 0 ≤ c₀ e := by
    intro e
    rw [hc₀def]
    dsimp only
    split
    · exact le_rfl
    · exact hc.nonneg e
  have hexp : ∀ a b : Fin n, c₀ s(a, b) = if a = b then 0 else c s(a, b) := by
    intro a b
    rw [hc₀def]
    simp [Sym2.mk_isDiag_iff]
  have hc₀ : IsMetric c₀ := by
    refine ⟨hc₀nn, fun u v w => ?_⟩
    rw [hexp, hexp, hexp]
    by_cases huw : u = w
    · rw [ite_eq_left huw]
      have h1 : (0 : ℝ) ≤ if u = v then (0 : ℝ) else c s(u, v) := by
        by_cases h : u = v
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; exact hc.nonneg _
      have h2 : (0 : ℝ) ≤ if v = w then (0 : ℝ) else c s(v, w) := by
        by_cases h : v = w
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; exact hc.nonneg _
      linarith
    · rw [ite_eq_right huw]
      by_cases huv : u = v
      · rw [ite_eq_left huv, ite_eq_right (by rw [← huv]; exact huw), huv]
        linarith
      · rw [ite_eq_right huv]
        by_cases hvw : v = w
        · rw [ite_eq_left hvw, ← hvw]
          linarith
        · rw [ite_eq_right hvw]
          exact hc.triangle u v w
  have hlpc : lpCost c₀ x₀ = lpCost c x := by
    rw [lpCost, lpCost]
    refine Finset.sum_congr rfl fun e he => ?_
    have hd : ¬ e.IsDiag := by simpa [edgeFinset] using he
    rw [hcoff e hd, hxoff e hd]
  have hx₀mem : x₀ ∈ subtourLP n := by
    have hcut : ∀ S : Finset (Fin n), cutSum x₀ S = cutSum x S := by
      intro S
      refine Finset.sum_congr rfl fun e he => ?_
      have hd : ¬ e.IsDiag := by
        intro hdiag
        obtain ⟨u, hu, w, hw, rfl⟩ := mem_cutEdges_iff'.mp he
        rw [Sym2.mk_isDiag_iff] at hdiag
        exact hw (hdiag ▸ hu)
      exact hxoff e hd
    refine ⟨fun e => ?_, fun v => ?_, fun S h1 h2 => ?_⟩
    · rw [hx₀def]; dsimp only; split
      · exact le_rfl
      · exact hx.1 e
    · rw [hcut]; exact hx.2.1 v
    · rw [hcut]; exact hx.2.2 S h1 h2
  -- the split instance
  set p : Fin n := ⟨0, by omega⟩ with hpdef
  obtain ⟨v', w', hham', hcost'⟩ :=
    H (n + 1) (by omega) (splitCost c₀ p) (isMetric_splitCost hc₀ p)
      (splitPoint x₀ p) (splitPoint_mem_subtourLP hx₀mem hx₀diag p) (splitRoot p)
      (splitPoint_root x₀ p) (splitCost_root p (hc₀diag p)) (split_twin x₀ p)
  -- the route through the old vertices
  have hsupp : w'.support = v' :: w'.support.tail :=
    (SimpleGraph.Walk.cons_tail_support w').symm
  have hlastW : w'.support.getLastD v' = v' := by
    have h1 : w'.support.getLast? = some v' := by
      rw [List.getLast?_eq_some_getLast (by simp), SimpleGraph.Walk.getLast_support]
    simp [List.getLastD_eq_getLast?, h1]
  have hlastT : w'.support.tail.getLastD v' = v' := by
    conv_lhs => rw [← List.getLastD_cons (a := v') (b := v') (l := w'.support.tail)]
    rw [SimpleGraph.Walk.cons_tail_support, hlastW]
  have hmapcons : mergeMap p v' :: (w'.support.tail.map (mergeMap p))
      = w'.support.map (mergeMap p) := by
    conv_rhs => rw [hsupp]
    rfl
  have hall : ∀ u : Fin n, u ∈ mergeMap p v' :: (w'.support.tail.map (mergeMap p)) := by
    intro u
    rw [hmapcons]
    exact List.mem_map.mpr ⟨u.castSucc, hham'.mem_support _, mergeMap_castSucc p u⟩
  have hlastL : (w'.support.tail.map (mergeMap p)).getLastD (mergeMap p v')
      = mergeMap p v' := by
    rw [List.getLastD_map, hlastT]
  obtain ⟨Hcyc, hham, hcost⟩ :=
    exists_hamiltonianCycle_le_of_list (c := c₀) hc₀ hn hall hlastL
  refine ⟨mergeMap p v', Hcyc, hham, ?_⟩
  have hlistcost : listCost c₀ (mergeMap p v' :: (w'.support.tail.map (mergeMap p)))
      = tourCost (splitCost c₀ p) w' := by
    rw [hmapcons, listCost_map, tourCost, sum_edges_eq_listCost]
    rfl
  have htourc : tourCost c Hcyc = tourCost c₀ Hcyc := by
    rw [tourCost, tourCost]
    congr 1
    refine List.map_congr_left fun e he => ?_
    exact (hcoff e (not_isDiag_of_mem_walk_edges he)).symm
  rw [htourc, ← hlpc, ← lpCost_splitCost hc₀diag p]
  calc tourCost c₀ Hcyc
      ≤ listCost c₀ (mergeMap p v' :: (w'.support.tail.map (mergeMap p))) := hcost
    _ = tourCost (splitCost c₀ p) w' := hlistcost
    _ ≤ r * lpCost (splitCost c₀ p) (splitPoint x₀ p) := hcost'

variable {x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {A B U : Finset (Fin n)}

/-- A cut separating the copies, with at least one old vertex on each
side, has mass at least three. -/
theorem Twin.separation (ht : Twin x r) (hx : x ∈ subtourLP n) (h₁ : x r.edge = 1)
    (ha : A.Nonempty) (hr : AvoidsRootEdge r A) (hp : A ∪ ({r.u₀} ∪ {r.v₀}) ≠ univ) :
    3 ≤ cutSum x (A ∪ {r.v₀}) := by
  have hu : Disjoint A {r.u₀} := disjoint_singleton_right.mpr hr.1
  have hv : Disjoint A {r.v₀} := disjoint_singleton_right.mpr hr.2
  have hd : Disjoint ({r.u₀} : Finset (Fin n)) {r.v₀} := by simp [r.ne]
  have eq : pairSum x A {r.u₀} = pairSum x A {r.v₀} := by
    simp only [pairSum, sum_singleton]
    exact sum_congr rfl fun i hi => ht i (by rintro rfl; exact hr.1 hi)
      (by rintro rfl; exact hr.2 hi)
  have hroot : pairSum x {r.u₀} {r.v₀} = 1 := by
    simpa [pairSum,RootEdge.edge] using h₁
  have hs := cutSum_add_cutSum_of_disjoint x hd
  have hw := cutSum_add_cutSum_of_disjoint x (disjoint_union_right.mpr ⟨hu,hv⟩)
  rw [pairSum_union_right x A hd,eq] at hw
  have lo := hx.2.2 A ha (fun he => hr.1 (he.symm ▸ mem_univ _))
  have hi := hx.2.2 _ (ha.mono subset_union_left) hp
  linarith only [lo,hi,hs,hw,hroot,hx.2.1 r.u₀,hx.2.1 r.v₀,
    cutSum_add_cutSum_of_disjoint x hv]

theorem Twin.avoids (ht : Twin x r) (hx : x ∈ subtourLP n) (h₁ : x r.edge = 1)
    (h : Geometry.Marked x r.u₀ A B) (ha : r.v₀ ∉ A) (hb : r.v₀ ∉ B)
    (hu : Geometry.Extremal x r.u₀ A B U) : AvoidsRootEdge r U := by
  refine ⟨hu.root, fun hv => ?_⟩
  have hsub : A ⊆ U.erase r.v₀ := fun _ he =>
    mem_erase.mpr ⟨by rintro rfl; exact ha he,hu.inside he⟩
  have hp : U.erase r.v₀ ∪ ({r.u₀} ∪ {r.v₀}) ≠ univ := by
    obtain ⟨i,hi⟩ := h.right
    intro he
    have hi' : i ∈ U.erase r.v₀ ∪ ({r.u₀} ∪ {r.v₀}) := he.symm ▸ mem_univ _
    have hn : i ∉ U := fun hh => disjoint_left.mp hu.outside hh hi
    have hne : i ≠ r.u₀ := by rintro rfl; exact h.root₂ hi
    have hne' : i ≠ r.v₀ := by rintro rfl; exact hb hi
    simp [hn,hne,hne'] at hi'
  have hl := ht.separation hx h₁ (h.left.mono hsub)
    ⟨fun he => hu.root (mem_erase.mp he).2,notMem_erase _ _⟩ hp
  rw [union_singleton,insert_erase hv] at hl
  linarith only [hl,hu.bound h]

end RecursiveTSP
