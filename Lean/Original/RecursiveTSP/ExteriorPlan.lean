import RecursiveTSP.Activation

/-!
# The first deletion rule, from local repairs to a tour

A plan gives a decomposition of a sampled tree into fixed copies, reserved
labels, and a disjoint set of replaced copies at each proposed site. The
two local sides are tested with the *original* lower-rank links. Induction
on rank proves that simultaneous activation works. The weights and prices
are in the original cost units, without normalizing the LP objective.
-/

noncomputable section
namespace RecursiveTSP
open TSPGap Finset Pricing Activation

variable {n : ℕ} {c x y : Sym2 (Fin n) → ℝ} {T : Finset (Sym2 (Fin n))}

/-- A shore S does not split A. -/
def NoSplit (A S : Finset (Fin n)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, (u ∈ S ↔ v ∈ S)

/-- Data of one exterior-link proposal per selected region.
The old edges are all the extra internal attachments at the site.
The reserved labels stay separate, including when their sites are inactive.
The local cut condition records the two connected sides of an isolated
repair, using only edges internal to the region. -/
structure ExteriorPlan (c x : Sym2 (Fin n) → ℝ) (T : Finset (Sym2 (Fin n))) where
  k : ℕ
  fixed : Edges n
  label : Fin k → Sym2 (Fin n)
  edit : Fin k → Bool → Edges n
  U : Fin k → Finset (Fin n)
  P : Fin k → Finset (Fin n)
  s : Fin k → ℝ
  initial : T.val = fixed + (∑ i, edit i false) + copies univ label
  inside : ∀ i, U i ⊆ P i
  reserved : ∀ i, label i ∈ cutEdges (U i) ∧ label i ∉ cutEdges (P i)
  old : ∀ i, ∀ e ∈ edit i false, e ∈ cutEdges (U i) ∧ e ∉ cutEdges (P i)
  new : ∀ i, ∀ e ∈ edit i true, ¬ e.IsDiag ∧ e ∉ cutEdges (U i)
  sides : ∀ i, ∀ S : Finset (Fin n),
    (∀ e ∈ fixed, e ∉ cutEdges S) → (∀ e ∈ edit i true, e ∉ cutEdges S) →
    (∀ j, (P j).card < (P i).card →
      (∀ e ∈ edit j false, e ∉ cutEdges S) ∧ label j ∉ cutEdges S) →
    NoSplit (U i) S ∧ NoSplit (P i \ U i) S
  incident : ∀ i, crossings (U i) T.val = (edit i false).card + 2
  upward : ∀ i j, i ≠ j → label j ∈ cutEdges (U i) → (P i).card < (P j).card
  floor_nonneg : ∀ i, 0 ≤ s i
  floor_le : ∀ i, s i ≤ c (label i)
  external : ∀ i, (∑ e ∈ cutEdges (U i) ∩ cutEdges (P i), x e) ≤ 0.8
  repair : ∀ i, cost c (edit i true) ≤ cost c (edit i false) +
    0.0046 * s i * (edit i false).card

namespace ExteriorPlan
variable (p : ExteriorPlan c x T)

def forbidden (i : Fin p.k) := cutEdges (p.U i) ∩ cutEdges (p.P i)
def rank (i : Fin p.k) := (p.P i).card
def conflict (i j : Fin p.k) : Prop := i ≠ j ∧ p.label j ∈ cutEdges (p.U i)
def weight (i : Fin p.k) := p.s i * (1 - ∑ e ∈ p.forbidden i, x e)
def extra (i : Fin p.k) := 0.0046 * p.s i * (p.edit i false).card

/-- The sum of the selected scores s·Z in Section 4. -/
def score := ∑ i, (p.weight i / 8 - p.extra i / 2)

def free (b : Bits p.k) := p.fixed + ∑ j, p.edit j (b j)
def graph (b : Bits p.k) := p.free b + copies univ p.label
def forest (b : Bits p.k) (D : Finset (Fin p.k)) :=
  p.free b + copies (univ \ D) p.label

private theorem crossing_add (S : Finset (Fin n)) (A B : Edges n) :
    crossings S (A+B) = crossings S A + crossings S B := by
  simp only [crossings, Multiset.filter_add, Multiset.card_add]

private theorem crossing_sum {k : ℕ} (S : Finset (Fin n)) (A : Fin k → Edges n)
    (F : Finset (Fin k)) : crossings S (∑ i ∈ F, A i) = ∑ i ∈ F, crossings S (A i) := by
  induction F using Finset.induction_on with
  | empty => simp [crossings]
  | @insert i F hi ih => rw [sum_insert hi, sum_insert hi, crossing_add, ih]

private theorem cost_sum {k : ℕ} (c : Sym2 (Fin n) → ℝ) (A : Fin k → Edges n)
    (F : Finset (Fin k)) : cost c (∑ i ∈ F, A i) = ∑ i ∈ F, cost c (A i) := by
  induction F using Finset.induction_on with
  | empty => simp [cost]
  | @insert i F hi ih => rw [sum_insert hi, sum_insert hi, cost_add, ih]

private theorem crossing_copies (S : Finset (Fin n)) (D : Finset (Fin p.k)) :
    crossings S (copies D p.label) = (D.filter fun j => p.label j ∈ cutEdges S).card := by
  rw [crossings, copies, Multiset.filter_map, Multiset.card_map, card_def, filter_val]
  rfl

private theorem assemble (b : Bits p.k) (D : Finset (Fin p.k)) :
    p.forest b D + copies D p.label = p.graph b := by
  have hd : Disjoint (univ \ D) D := by
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 h'
  have he : (univ \ D).val + D.val = univ.val := by
    rw [← disjUnion_val _ _ hd, disjUnion_eq_union, sdiff_union_of_subset (subset_univ _)]
  rw [forest, graph, add_assoc, copies, copies, copies, ← Multiset.map_add, he]

private theorem initial_graph : p.graph (fun _ => false) = T.val := p.initial.symm

private theorem crossing_form (i : Fin p.k) (b : Bits p.k) :
    crossings (p.U i) (p.graph b) =
      (crossings (p.U i) p.fixed + crossings (p.U i) (copies univ p.label)) +
      ∑ j, crossings (p.U i) (p.edit j (b j)) := by
  rw [graph, free, crossing_add, crossing_add, crossing_sum]
  omega

private theorem edit_old (i : Fin p.k) :
    crossings (p.U i) (p.edit i false) = (p.edit i false).card := by
  unfold crossings
  rw [Multiset.filter_eq_self.mpr (fun e he => (p.old i e he).1)]

private theorem edit_new (i : Fin p.k) :
    crossings (p.U i) (p.edit i true) = 0 := by
  unfold crossings
  rw [Multiset.filter_eq_nil.mpr (fun e he => (p.new i e he).2)]
  rfl

private theorem alone (i : Fin p.k) :
    crossings (p.U i) (p.graph (onlyBit i)) = 2 := by
  have h := p.incident i
  rw [← p.initial_graph, p.crossing_form, ← sum_erase_add _ _ (mem_univ i), p.edit_old] at h
  rw [p.crossing_form, ← sum_erase_add _ _ (mem_univ i)]
  have heq : (∑ j ∈ univ.erase i, crossings (p.U i) (p.edit j (onlyBit i j))) =
      ∑ j ∈ univ.erase i, crossings (p.U i) (p.edit j false) := by
    refine sum_congr rfl fun j hj => ?_
    simp [onlyBit,(mem_erase.mp hj).1]
  rw [heq, show onlyBit i i = true by simp [onlyBit], p.edit_new]
  omega

private theorem conflict_unique (i j l : Fin p.k)
    (hj : p.conflict i j) (hl : p.conflict i l) : j = l := by
  let F := univ.filter fun j => p.label j ∈ cutEdges (p.U i)
  have h := p.alone i
  rw [graph, crossing_add, p.crossing_copies] at h
  have hF : F.card ≤ 2 := by unfold F; omega
  by_contra hne
  have hs : {i,j,l} ⊆ F := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [F, (p.reserved _).1, hj.2, hl.2]
  have h3 := card_le_card hs
  rw [card_insert_of_notMem (by simp [hj.1,hl.1]), card_pair hne] at h3
  omega

private theorem crosses_iff (S : Finset (Fin n)) (u v : Fin n) :
    s(u,v) ∈ cutEdges S ↔ (u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S) := by
  constructor
  · intro h
    obtain ⟨a,ha,b,hb,hab⟩ := mem_cutEdges_iff''.mp h
    rcases Sym2.eq_iff.mp hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨ha,mem_compl.mp hb⟩
    · exact Or.inr ⟨ha,mem_compl.mp hb⟩
  · rintro (⟨hu,hv⟩|⟨hv,hu⟩)
    · exact mem_cutEdges_iff''.mpr ⟨_,hu,_,mem_compl.mpr hv,rfl⟩
    · exact mem_cutEdges_iff''.mpr ⟨_,hv,_,mem_compl.mpr hu,Sym2.eq_swap⟩

private theorem endpoints {i : Fin p.k} {e : Sym2 (Fin n)}
    (h : e ∈ cutEdges (p.U i) ∧ e ∉ cutEdges (p.P i)) :
    ∃ u ∈ p.U i, ∃ v ∈ p.P i \ p.U i, e = s(u,v) := by
  obtain ⟨he,hp⟩ := h
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp he
  refine ⟨u,hu,v,mem_sdiff.mpr ⟨?_,mem_compl.mp hv⟩,rfl⟩
  by_contra hn
  exact hp (mem_cutEdges_iff''.mpr ⟨_,p.inside i hu,_,mem_compl.mpr hn,rfl⟩)

private theorem equivalent {i : Fin p.k} {S : Finset (Fin n)}
    (h : NoSplit (p.U i) S ∧ NoSplit (p.P i \ p.U i) S) {e : Sym2 (Fin n)}
    (he : e ∈ cutEdges (p.U i) ∧ e ∉ cutEdges (p.P i)) :
    e ∈ cutEdges S ↔ p.label i ∈ cutEdges S := by
  obtain ⟨u,hu,v,hv,rfl⟩ := p.endpoints he
  obtain ⟨a,ha,d,hd,hlabel⟩ := p.endpoints (p.reserved i)
  rw [hlabel, crosses_iff, crosses_iff, h.1 u hu a ha, h.2 v hv d hd]

/-- Local side connectivity survives simultaneous edits at every scale.
A lower original attachment is either still present or has endpoints
joined through its own lower label and two reconnected sides. -/
private theorem simultaneous (b : Bits p.k) (S : Finset (Fin n))
    (hf : ∀ e ∈ p.free b, e ∉ cutEdges S)
    (i : Fin p.k) (hi : b i = true)
    (hl : ∀ j, p.rank j < p.rank i → p.label j ∉ cutEdges S) :
    NoSplit (p.U i) S ∧ NoSplit (p.P i \ p.U i) S := by
  have hedit (j) (e) (he : e ∈ p.edit j (b j)) : e ∉ cutEdges S :=
    hf e (Multiset.mem_add.mpr (.inr (Multiset.mem_sum.mpr ⟨j,mem_univ _,he⟩)))
  induction hr : p.rank i using Nat.strong_induction_on generalizing i with
  | _ r ih =>
    apply p.sides i S (fun e he => hf e (Multiset.mem_add.mpr (.inl he)))
      (fun e he => hedit i e (hi.symm ▸ he))
    intro j hj
    change p.rank j < p.rank i at hj
    refine ⟨?_,hl j hj⟩
    intro e he
    cases hb : b j with
    | false => exact hedit j e (hb.symm ▸ he)
    | true =>
      have hside := ih (p.rank j) (hj.trans_eq hr) j hb
        (fun l h => hl l (h.trans hj)) rfl
      exact fun hc => hl j hj ((p.equivalent hside (p.old j e he)).mp hc)

private theorem connected (hT : IsSpanningTree n T) (b : Bits p.k) :
    (support (p.graph b)).Connected := by
  classical
  have : Nonempty (Fin n) := hT.2.2.nonempty
  refine ⟨?_⟩
  intro u v
  by_contra hbad
  let S := univ.filter fun z => (support (p.graph b)).Reachable u z
  have hu : u ∈ S := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl _⟩
  have hv : v ∉ S := fun h => hbad (mem_filter.mp h).2
  have hm : ∀ e ∈ p.graph b, e ∉ cutEdges S := by
    intro e he hs
    obtain ⟨a,ha,d,hd,rfl⟩ := mem_cutEdges_iff''.mp hs
    have hadj : (support (p.graph b)).Adj a d :=
      ⟨he, fun h => mem_compl.mp hd (h ▸ ha)⟩
    exact mem_compl.mp hd
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.trans hadj.reachable⟩)
  have hf : ∀ e ∈ p.free b, e ∉ cutEdges S :=
    fun e he => hm e (Multiset.mem_add.mpr (.inl he))
  have hl (j) : p.label j ∉ cutEdges S :=
    hm _ (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨j,mem_univ _,rfl⟩)))
  obtain ⟨path⟩ := hT.2.2.preconnected u v
  obtain ⟨d,-,ha,hd⟩ := path.exists_boundary_dart {z | z ∈ S} hu hv
  have hcross : s(d.fst,d.snd) ∈ cutEdges S :=
    mem_cutEdges_iff''.mpr ⟨_,ha,_,mem_compl.mpr hd,rfl⟩
  have horig : s(d.fst,d.snd) ∈ T.val := d.adj.1
  rw [p.initial] at horig
  rcases Multiset.mem_add.mp horig with h | h
  · rcases Multiset.mem_add.mp h with hf' | ho
    · exact hf _ (Multiset.mem_add.mpr (.inl hf')) hcross
    obtain ⟨i,-,hi⟩ := Multiset.mem_sum.mp ho
    cases hb : b i with
    | false =>
      exact hf _ (Multiset.mem_add.mpr (.inr (Multiset.mem_sum.mpr
        ⟨i,mem_univ _,hb.symm ▸ hi⟩))) hcross
    | true =>
      have hside := p.simultaneous b S hf i hb (fun j _ => hl j)
      exact hl i ((p.equivalent hside (p.old i _ hi)).mp hcross)
  · exact hm _ (Multiset.mem_add.mpr (.inr h)) hcross

private theorem loopless (hT : IsSpanningTree n T) (b : Bits p.k)
    (e) (he : e ∈ p.graph b) : ¬e.IsDiag := by
  have hold : e ∈ p.graph (fun _ => false) → ¬e.IsDiag := by
    rw [p.initial_graph]
    exact hT.1 e
  rcases Multiset.mem_add.mp he with h | h
  · rcases Multiset.mem_add.mp h with h | h
    · exact hold (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl h))))
    obtain ⟨i,hi,he⟩ := Multiset.mem_sum.mp h
    cases hb : b i with
    | true => exact (p.new i e (hb ▸ he)).1
    | false =>
      exact hold (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
        (Multiset.mem_sum.mpr ⟨i,hi,hb ▸ he⟩)))))
  · exact hold (Multiset.mem_add.mpr (.inr h))

private theorem tests (hT : IsSpanningTree n T) (b : Bits p.k) (D : Finset (Fin p.k))
    (hD : ∀ i ∈ D, b i = true ∧ Even (crossings (p.U i) (p.graph b)))
    (hind : ∀ i ∈ D, ∀ j ∈ D, ¬p.conflict i j) :
    RankedTests (p.forest b D) D p.label p.forbidden p.U p.rank := by
  refine ⟨by rw [p.assemble]; exact p.connected hT b, ?_, ?_⟩
  · intro i hi
    have hone : D.filter (fun j => p.label j ∈ cutEdges (p.U i)) = {i} := by
      ext j
      rw [mem_filter, mem_singleton]
      constructor
      · intro h
        by_contra hne
        exact hind i hi j h.1 ⟨Ne.symm hne,h.2⟩
      · rintro rfl
        exact ⟨hi,(p.reserved _).1⟩
    have he := (hD i hi).2
    rw [← p.assemble b D, crossing_add, p.crossing_copies, hone, card_singleton,
      Nat.even_iff] at he
    rw [Nat.odd_iff]
    omega
  · intro i hi S hs hf hl e he hnot
    have hfree : ∀ f ∈ p.free b, f ∉ cutEdges S :=
      fun f h => hf f (Multiset.mem_add.mpr (.inl h))
    have hlow (j) (hj : p.rank j < p.rank i) : p.label j ∉ cutEdges S := by
      by_cases h : j ∈ D
      · exact hl j h hj
      · exact hf _ (Multiset.mem_add.mpr (.inr
          (mem_copies.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,h⟩,rfl⟩)))
    have hh := p.simultaneous b S hfree i (hD i hi).1 hlow
    exact (p.equivalent hh ⟨he,fun h => hnot (mem_inter.mpr ⟨he,h⟩)⟩).mpr hs

private theorem cost_graph (b : Bits p.k) :
    cost c (p.graph b) ≤ (∑ e ∈ T, c e) + ∑ i, if b i then p.extra i else 0 := by
  have hT : (∑ e ∈ T, c e) = cost c (p.graph (fun _ => false)) := by
    rw [p.initial_graph, cost, sum_eq_multiset_sum]
  have hsum : (∑ i, cost c (p.edit i (b i))) ≤
      (∑ i, cost c (p.edit i false)) + ∑ i, if b i then p.extra i else 0 := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    cases b i
    · simp
    · exact p.repair i
  rw [hT]
  simp only [graph,free,cost_add,cost_sum]
  linarith

/-- Pointwise guarantee conditioned on one sampled tree, before averaging. -/
theorem tour_for_tree (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hT : IsSpanningTree n T) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤
        (∑ e ∈ T, c e) + lpCost c x / 2 - p.score := by
  have hw (i) : 0 ≤ 1 - ∑ e ∈ p.forbidden i, x e := by
    unfold forbidden
    linarith [p.external i]
  obtain ⟨b,D,hD,hind,hscore⟩ := Activation.select p.rank p.conflict
    (fun i j h => p.upward i j h.1 h.2) p.conflict_unique
    (fun i b => crossings (p.U i) (p.graph b))
    (fun i => crossings (p.U i) p.fixed + crossings (p.U i) (copies univ p.label))
    (fun i j b => crossings (p.U i) (p.edit j b)) p.crossing_form
    (fun i => by rw [p.alone]; exact even_two) p.weight p.extra
    (fun i => mul_nonneg (p.floor_nonneg i) (hw i))
  have hf (e) (he : e ∈ p.forest b D) : ¬e.IsDiag :=
    p.loopless hT b e (by rw [← p.assemble b D]; exact Multiset.mem_add.mpr (.inl he))
  have hl (i) (_hi : i ∈ D) : ¬(p.label i).IsDiag :=
    p.loopless hT b _ (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_univ _,rfl⟩)))
  obtain ⟨v,w,hham,hcost⟩ := pricing_ranked hn hc hx _ D _ _ hf hl (p.tests hT b D hD hind)
  have hfloor : (∑ i ∈ D, p.weight i) ≤
      ∑ i ∈ D, c (p.label i) * (1 - ∑ e ∈ p.forbidden i, x e) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (p.floor_le i) (hw i)
  rw [p.assemble] at hcost
  refine ⟨v,w,hham,?_⟩
  unfold score
  linarith only [hcost,hfloor,hscore,p.cost_graph b]

/-- Total score over the support of the tree distribution. -/
def meanScore (μ : TreeDist n y)
    (plans : ∀ T, μ.prob T ≠ 0 → ExteriorPlan c x T) :=
  μ.expect (fun T => if h : μ.prob T ≠ 0 then (plans T h).score else 0)

/-- Tour existence for the exterior rule at any certified expected score.
The split-root vertex set can be used directly, with its zero-cost edge. -/
theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (μ : TreeDist n y) (hcost : lpCost c y ≤ lpCost c x)
    (plans : ∀ T, μ.prob T ≠ 0 → ExteriorPlan c x T)
    {q : ℝ} (hq : q ≤ meanScore μ plans) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ 3 / 2 * lpCost c x - q := by
  let s := fun T => if h : μ.prob T ≠ 0 then (plans T h).score else 0
  obtain ⟨T,ht,hle⟩ := μ.exists_le_expect (fun T => (∑ e ∈ T, c e) - s T)
  have hmean : μ.expect (fun T => (∑ e ∈ T, c e) - s T) = lpCost c y - meanScore μ plans := by
    have he : μ.expect (fun T => ∑ e ∈ T, c e) = lpCost c y := μ.expect_sum_eq c
    rw [← he]
    simp only [meanScore,s,TreeDist.expect,mul_sub,sum_sub_distrib]
  rw [hmean] at hle
  have hs : s T = (plans T ht).score := dite_eq_left ht
  rw [hs] at hle
  obtain ⟨v,w,hw,hb⟩ :=
    (plans T ht).tour_for_tree hn hc hx (μ.support_spanningTree T ht)
  exact ⟨v,w,hw,by linarith only [hb,hle,hcost,hq]⟩

end ExteriorPlan
end RecursiveTSP

