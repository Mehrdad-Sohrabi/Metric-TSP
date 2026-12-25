import RecursiveTSP.Baseline
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Pricing failed deletions

The edge multiset `F` is what remains of the connected multigraph after setting
aside the copies indexed by `D`. Neither the label map nor the forbidden sets
need be disjoint. The altered prices are used for the join only. The Euler
circuit and shortcut use the original metric.

The Euler and shortcut lemmas are from Troy Lee's TSPGap, as ported by
Mahdi JafariRaviz. The spanning-walk argument is adapted from TSPGap.Euler
(Copyright 2026 Troy Lee, Apache 2.0) to arbitrary edge multiplicities.
-/

namespace RecursiveTSP
namespace Pricing

open Finset TSPGap

variable {n : ℕ} {ι : Type*} {c x : Sym2 (Fin n) → ℝ}

abbrev Edges (n : ℕ) := Multiset (Sym2 (Fin n))

/-- Simple support graph, used only to ask about connectivity. -/
def support (F : Edges n) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | e ∈ F}

noncomputable def cost (c : Sym2 (Fin n) → ℝ) (F : Edges n) : ℝ :=
  (F.map c).sum

def copies (D : Finset ι) (label : ι → Sym2 (Fin n)) : Edges n :=
  D.val.map label

theorem cost_add (c : Sym2 (Fin n) → ℝ) (F G : Edges n) :
    cost c (F + G) = cost c F + cost c G := by
  rw [cost, Multiset.map_add, Multiset.sum_add]
  rfl

theorem cost_copies (c : Sym2 (Fin n) → ℝ) (D : Finset ι) (label : ι → Sym2 (Fin n)) :
    cost c (copies D label) = ∑ i ∈ D, c (label i) := by
  rw [cost, copies, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

theorem mem_copies {e : Sym2 (Fin n)} {D : Finset ι} {label : ι → Sym2 (Fin n)} :
    e ∈ copies D label ↔ ∃ i ∈ D, label i = e := by
  simp [copies]

/-- The odd set counts repeated labels with their multiplicity. -/
noncomputable def oddSet (F : Edges n) : Finset (Fin n) :=
  univ.filter fun v => Odd (mdeg F v)

/-- Number of copies that cross the shore. -/
def crossings (S : Finset (Fin n)) (F : Edges n) : ℕ :=
  Multiset.card (F.filter fun e => e ∈ cutEdges S)

theorem oddSet_parity (S : Finset (Fin n)) (F : Edges n)
    (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    (S ∩ oddSet F).card % 2 = crossings S F % 2 := by
  have hfil : S ∩ oddSet F = S.filter (fun v => mdeg F v % 2 = 1) := by
    ext v
    simp [oddSet, Nat.odd_iff]
  rw [hfil, ← sum_mod_two S (mdeg F)]
  clear hfil
  revert hF
  induction F using Multiset.induction_on with
  | empty => simp [mdeg_zero, crossings]
  | cons e F ih =>
    intro hF
    have hprev := ih fun f hf => hF f (Multiset.mem_cons.mpr (.inr hf))
    have hnew := card_filter_mem_mod_two (S := S) (hF e (Multiset.mem_cons_self _ _))
    have hstep : (∑ v ∈ S, mdeg (e ::ₘ F) v) =
        (S.filter fun v => v ∈ e).card + ∑ v ∈ S, mdeg F v := by
      simp only [mdeg_cons, sum_add_distrib, ← sum_filter]
      simp
    have hcross : crossings S (e ::ₘ F) =
        (if e ∈ cutEdges S then 1 else 0) + crossings S F := by
      simp only [crossings, Multiset.filter_cons]
      split_ifs <;> simp [add_comm]
    rw [hstep, hcross]
    by_cases hc : e ∈ cutEdges S
    · rw [ite_eq_left hc] at hnew ⊢
      omega
    · rw [ite_eq_right hc] at hnew ⊢
      omega

theorem even_oddSet (F : Edges n) (hF : ∀ e ∈ F, ¬ e.IsDiag) : Even (oddSet F).card := by
  have hcut : cutEdges (univ : Finset (Fin n)) = ∅ := by
    ext e
    simp [cutEdges]
  rw [Nat.even_iff, ← univ_inter (oddSet F), oddSet_parity _ F hF]
  simp [crossings, hcut]

theorem even_of_join {F : Edges n} {J : Finset (Sym2 (Fin n))}
    (hJ : IsJoin (oddSet F) J) (v : Fin n) : Even (mdeg (F + J.val) v) := by
  have hdegr : mdeg J.val v = degreeIn J v := by
    rw [mdeg, degreeIn, Finset.card_def, Finset.filter_val]
  have hodd : Odd (degreeIn J v) ↔ Odd (mdeg F v) := by
    have hm : v ∈ oddVerts J ↔ v ∈ oddSet F := by rw [show oddVerts J = _ from hJ]
    simpa only [oddVerts, oddSet, mem_filter, mem_univ, true_and] using hm
  rw [mdeg_add, hdegr, Nat.even_add, ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, hodd]

/-- An Eulerian multigraph can be shortcut to a tour of no larger cost. -/
theorem euler_tour (hn : 3 ≤ n) (hc : IsMetric c)
    (M : Edges n) (hM : ∀ e ∈ M, ¬ e.IsDiag)
    (heven : ∀ v, Even (mdeg M v)) (hconn : (support M).Connected) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ cost c M := by
  classical
  obtain ⟨G, hsub, htree⟩ := hconn.exists_isTree_le
  have hT : IsSpanningTree n G.edgeFinset := by
    refine ⟨fun _ h => SimpleGraph.not_isDiag_of_mem_edgeFinset h, ?_, ?_⟩
    · have hcard := htree.card_edgeFinset
      rw [Fintype.card_fin] at hcard
      omega
    · rw [SimpleGraph.coe_edgeFinset, SimpleGraph.fromEdgeSet_edgeSet]
      exact htree.connected
  have hTM : G.edgeFinset.val ≤ M := by
    rw [Finset.val_le_iff_val_subset]
    intro e he
    rw [support, SimpleGraph.le_fromEdgeSet_iff] at hsub
    exact hsub
      (SimpleGraph.mem_edgeFinset.mp (Finset.mem_val.mp he))
  obtain ⟨v, W, hW⟩ := exists_eulerian_closed_walk M hM heven hT hTM
  have hall : ∀ u : Fin n, u ∈ W.support := by
    intro u
    by_cases huv : u = v
    · subst huv; exact W.start_mem_support
    obtain ⟨q⟩ := htree.connected.preconnected u v
    cases q with
    | nil => exact absurd rfl huv
    | @cons _ w _ h q' =>
      have hmem : s(u, w) ∈ (W.edges : Multiset (Sym2 (Fin n))) := by
        rw [hW]
        exact (hsub h).1
      exact W.fst_mem_support_of_mem_edges (Multiset.mem_coe.mp hmem)
  obtain ⟨w, hw, hcost⟩ := exists_hamiltonianCycle_le_of_spanning_walk hc hn W hall
  refine ⟨v, w, hw, hcost.trans_eq ?_⟩
  change cost c (W.edges : Multiset (Sym2 (Fin n))) = _
  rw [hW]

/-- Charge a failure once for each reserved copy whose test is hit. -/
def triggered (D : Finset ι) (B : ι → Finset (Sym2 (Fin n))) (J : Finset (Sym2 (Fin n))) :
    Finset ι :=
  D.filter fun i => (J ∩ B i).Nonempty

noncomputable def price (c : Sym2 (Fin n) → ℝ) (D : Finset ι) (label : ι → Sym2 (Fin n))
    (B : ι → Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) : ℝ :=
  c e + ∑ i ∈ D, if e ∈ B i then 2 * c (label i) else 0

theorem price_nonneg (hc : IsMetric c) (D : Finset ι) (label : ι → Sym2 (Fin n))
    (B : ι → Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    0 ≤ price c D label B e := by
  refine add_nonneg (hc.nonneg e) (sum_nonneg fun i _ => ?_)
  split_ifs
  · exact mul_nonneg (by norm_num) (hc.nonneg _)
  · exact le_rfl

theorem lp_price_le (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (D : Finset ι) (label : ι → Sym2 (Fin n)) (B : ι → Finset (Sym2 (Fin n))) :
    lpCost (price c D label B) x ≤ lpCost c x +
      ∑ i ∈ D, 2 * c (label i) * (∑ e ∈ B i, x e) := by
  simp only [lpCost, price, add_mul, sum_add_distrib, sum_mul]
  apply add_le_add_right
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  simp only [ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, ← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg inter_subset_right fun e _ _ => hx.1 e)
    (mul_nonneg (by norm_num) (hc.nonneg _))

theorem triggered_cost_le (hc : IsMetric c)
    (D : Finset ι) (label : ι → Sym2 (Fin n)) (B : ι → Finset (Sym2 (Fin n)))
    (J : Finset (Sym2 (Fin n))) :
    (∑ e ∈ J, c e) + 2 * cost c (copies (triggered D B J) label) ≤
      ∑ e ∈ J, price c D label B e := by
  rw [cost_copies, mul_sum, triggered, sum_filter]
  simp only [price, sum_add_distrib]
  apply add_le_add_right
  rw [sum_comm (s := J) (t := D)]
  refine sum_le_sum fun i _ => ?_
  have hnn : ∀ e ∈ J, 0 ≤ (if e ∈ B i then 2 * c (label i) else 0) := by
    intro e _
    split_ifs
    · exact mul_nonneg (by norm_num) (hc.nonneg _)
    · exact le_rfl
  split_ifs with hit
  · obtain ⟨e, he⟩ := hit
    obtain ⟨heJ, heB⟩ := mem_inter.mp he
    simpa only [ite_eq_left heB] using single_le_sum hnn heJ
  · exact sum_nonneg hnn

/-- General price comparison. It only uses the assumption that `O` is even. -/
theorem priced_join (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {O : Finset (Fin n)} (hO : Even O.card)
    (D : Finset ι) (label : ι → Sym2 (Fin n)) (B : ι → Finset (Sym2 (Fin n))) :
    ∃ J : Finset (Sym2 (Fin n)), (∀ e ∈ J, ¬ e.IsDiag) ∧ IsJoin O J ∧
      (∑ e ∈ J, c e) + 2 * cost c (copies (triggered D B J) label) ≤
        lpCost c x / 2 + ∑ i ∈ D, c (label i) * (∑ e ∈ B i, x e) := by
  obtain ⟨J, hJ, hp, hcost⟩ := half_join hx hO (price_nonneg hc D label B)
  refine ⟨J, hJ, hp, (triggered_cost_le hc D label B J).trans (hcost.trans ?_)⟩
  have h := lp_price_le hc hx D label B
  simp only [mul_assoc, ← mul_sum] at h
  linarith

/-- The graph obtained by restoring one copy of each triggered edge needs to be
connected. We will add a second copy to preserve parity. -/
def Restores (F : Edges n) (D : Finset ι) (label : ι → Sym2 (Fin n))
    (B : ι → Finset (Sym2 (Fin n))) : Prop :=
  ∀ J : Finset (Sym2 (Fin n)), (∀ e ∈ J, ¬ e.IsDiag) → IsJoin (oddSet F) J →
    (support (F + J.val + copies (triggered D B J) label)).Connected

/-- Lemma 3.1 at the original cost scale. Restoring the full triggered set is
enough for a bound, even if a cheaper reconnection is possible. -/
theorem pricing (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (F : Edges n) (D : Finset ι) (label : ι → Sym2 (Fin n))
    (B : ι → Finset (Sym2 (Fin n)))
    (hF : ∀ e ∈ F, ¬ e.IsDiag) (hD : ∀ i ∈ D, ¬ (label i).IsDiag)
    (hrest : Restores F D label B) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤
        cost c (F + copies D label) + lpCost c x / 2 -
          ∑ i ∈ D, c (label i) * (1 - ∑ e ∈ B i, x e) := by
  obtain ⟨J, hJ, hp, hcost⟩ := priced_join hc hx (even_oddSet F hF) D label B
  let R := copies (triggered D B J) label
  have hR : ∀ e ∈ R, ¬ e.IsDiag := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := mem_copies.mp he
    exact hD i (mem_filter.mp hi).1
  have hdiag : ∀ e ∈ F + J.val + R + R, ¬ e.IsDiag := by
    intro e he
    simp only [Multiset.mem_add, Finset.mem_val] at he
    rcases he with ((h | h) | h) | h
    · exact hF _ h
    · exact hJ _ h
    · exact hR _ h
    · exact hR _ h
  have hconn : (support (F + J.val + R + R)).Connected := by
    have h : support (F + J.val + R) ≤ support (F + J.val + R + R) := by
      intro a b hab
      exact ⟨Multiset.mem_add.mpr (.inl hab.1), hab.ne⟩
    exact (hrest J hJ hp).mono h
  have heven : ∀ v, Even (mdeg (F + J.val + R + R) v) := by
    intro v
    rw [mdeg_add, mdeg_add, add_assoc]
    exact (even_of_join hp v).add (Even.add_self _)
  obtain ⟨v, w, hw, hbound⟩ := euler_tour hn hc _ hdiag heven hconn
  refine ⟨v, w, hw, hbound.trans ?_⟩
  have hJcost : cost c J.val = ∑ e ∈ J, c e := by rw [cost, sum_eq_multiset_sum]
  simp only [cost_add, hJcost, cost_copies c D label, mul_sub, mul_one, sum_sub_distrib]
  change (∑ e ∈ J, c e) + 2 * cost c R ≤ _ at hcost
  linarith

/-! ## Simultaneous replacement by odd shores

When seeking a contradiction to connectivity, consider the crossing reserved
copy of smallest rank. The hypotheses below only need the fact that no earlier
copy and no edge of F crosses that cut. Thus this test applies to recursive
arguments in which the earlier components have already been reconnected.
-/

/-- Every odd test shore forces a join edge across it. -/
theorem join_crosses {F : Edges n} (hF : ∀ e ∈ F, ¬ e.IsDiag)
    {J : Finset (Sym2 (Fin n))} (hJ : ∀ e ∈ J, ¬ e.IsDiag)
    (hp : IsJoin (oddSet F) J) {U : Finset (Fin n)} (hodd : Odd (crossings U F)) :
    ∃ e ∈ J, e ∈ cutEdges U := by
  have h : Odd (U ∩ oddVerts J).card := by
    rw [show oddVerts J = _ from hp, Nat.odd_iff, oddSet_parity U F hF]
    exact Nat.odd_iff.mp hodd
  have h' := odd_cutEdges_inter_of_odd_inter_oddVerts hJ h
  have hpos : 0 < (cutEdges U ∩ J).card := by
    rw [Nat.odd_iff] at h'
    omega
  obtain ⟨e, he⟩ := card_pos.mp hpos
  exact ⟨e, (mem_inter.mp he).2, (mem_inter.mp he).1⟩

/-- A rank specifies the order in which reservations can be resolved. For
each cut missing F and the earlier labels, every allowed crossing of U must
also cross that cut if it separates the endpoints of the reserved copy. -/
def RankedTests (F : Edges n) (D : Finset ι) (label : ι → Sym2 (Fin n))
    (B : ι → Finset (Sym2 (Fin n))) (U : ι → Finset (Fin n)) (rank : ι → ℕ) : Prop :=
  (support (F + copies D label)).Connected ∧
  (∀ i ∈ D, Odd (crossings (U i) F)) ∧
  ∀ i ∈ D, ∀ S : Finset (Fin n), label i ∈ cutEdges S →
    (∀ e ∈ F, e ∉ cutEdges S) →
    (∀ j ∈ D, rank j < rank i → label j ∉ cutEdges S) →
    ∀ e ∈ cutEdges (U i), e ∉ B i → e ∈ cutEdges S

theorem restores_of_ranked {F : Edges n} (hF : ∀ e ∈ F, ¬ e.IsDiag)
    {D : Finset ι} {label : ι → Sym2 (Fin n)} {B : ι → Finset (Sym2 (Fin n))}
    {U : ι → Finset (Fin n)} {rank : ι → ℕ} (ht : RankedTests F D label B U rank) :
    Restores F D label B := by
  classical
  obtain ⟨hG, hodd, htest⟩ := ht
  intro J hJ hp
  let M := F + J.val + copies (triggered D B J) label
  have : Nonempty (Fin n) := hG.nonempty
  refine ⟨?_⟩
  intro a b
  by_contra hbad
  let S := univ.filter fun v => (support M).Reachable a v
  have ha : a ∈ S := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.refl _⟩
  have hb : b ∉ S := fun h => hbad (mem_filter.mp h).2
  have hmiss : ∀ e ∈ M, e ∉ cutEdges S := by
    intro e he heS
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_cutEdges_iff''.mp heS
    have huv : u ≠ v := fun h => (mem_compl.mp hv) (h ▸ hu)
    have hadj : (support M).Adj u v := ⟨he, huv⟩
    exact (mem_compl.mp hv)
      (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.trans hadj.reachable⟩)
  have hmF : ∀ e ∈ F, e ∉ cutEdges S := fun e he =>
    hmiss e (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl he))))
  obtain ⟨p⟩ := hG.preconnected a b
  obtain ⟨d, -, hu, hv⟩ := p.exists_boundary_dart {v | v ∈ S} ha hb
  have hcross : s(d.fst, d.snd) ∈ cutEdges S :=
    mem_cutEdges_iff''.mpr ⟨_, hu, _, mem_compl.mpr hv, rfl⟩
  have hed : s(d.fst, d.snd) ∈ F + copies D label :=
    d.adj.1
  have hne : (D.filter fun i => label i ∈ cutEdges S).Nonempty := by
    rcases Multiset.mem_add.mp hed with hf | hd
    · exact False.elim (hmF _ hf hcross)
    obtain ⟨i, hi, he⟩ := mem_copies.mp hd
    exact ⟨i, mem_filter.mpr ⟨hi, he.symm ▸ hcross⟩⟩
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ rank hne
  obtain ⟨hiD, hiS⟩ := mem_filter.mp hi
  have hlower : ∀ j ∈ D, rank j < rank i → label j ∉ cutEdges S := by
    intro j hj hlt hjS
    exact (not_le.mpr hlt) (hmin j (mem_filter.mpr ⟨hj, hjS⟩))
  obtain ⟨e, heJ, heU⟩ := join_crosses hF hJ hp (hodd i hiD)
  by_cases heB : e ∈ B i
  · have hit : i ∈ triggered D B J := mem_filter.mpr ⟨hiD, e, mem_inter.mpr ⟨heJ, heB⟩⟩
    exact hmiss _ (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i, hit, rfl⟩))) hiS
  · have heM : e ∈ M := Multiset.mem_add.mpr
      (.inl (Multiset.mem_add.mpr (.inr (mem_val.mpr heJ))))
    exact hmiss e heM (htest i hiD S hiS hmF hlower e heU heB)

theorem pricing_ranked (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (F : Edges n) (D : Finset ι) (label : ι → Sym2 (Fin n))
    (B : ι → Finset (Sym2 (Fin n)))
    (hF : ∀ e ∈ F, ¬ e.IsDiag) (hD : ∀ i ∈ D, ¬ (label i).IsDiag)
    {U : ι → Finset (Fin n)} {rank : ι → ℕ} (ht : RankedTests F D label B U rank) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤
        cost c (F + copies D label) + lpCost c x / 2 -
          ∑ i ∈ D, c (label i) * (1 - ∑ e ∈ B i, x e) :=
  pricing hn hc hx F D label B hF hD (restores_of_ranked hF ht)

end Pricing
end RecursiveTSP
