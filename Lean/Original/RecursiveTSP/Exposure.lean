import RecursiveTSP.Budget
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The exposed-vertex forest

The bipartite multigraph can have parallel edges. A separating cut
for the earliest surviving edge splits an arbitrary collection of edges.
Induction on those splits gives the forest bound without extracting a
cycle or reducing to the simple-graph case.
-/
noncomputable section
namespace RecursiveTSP.Price.Exposure
open Finset Classical

section Forest

variable {E V : Type*}

private theorem split_forest (l r : E → V) (rank : E → ℕ)
    (side : E → V → Prop)
    (hl : ∀ i, side i (l i)) (hr : ∀ i, ¬side i (r i))
    (hcut : ∀ i j, i ≠ j → rank i ≤ rank j → (side i (l j) ↔ side i (r j)))
    (F : Finset E) (W : Finset V) (hw : W.Nonempty)
    (ends : ∀ i ∈ F, l i ∈ W ∧ r i ∈ W) :
    F.card + 1 ≤ W.card := by
  revert W
  refine Finset.strongInductionOn F ?_
  intro F ih W hw ends
  rcases F.eq_empty_or_nonempty with rfl | hn
  · exact card_pos.mpr hw
  obtain ⟨i,hi,hmin⟩ := F.exists_min_image rank hn
  have left := ih ((F.erase i).filter fun j => side i (l j))
    (Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) (erase_ssubset hi))
    (W.filter (side i)) ⟨l i,mem_filter.mpr ⟨(ends i hi).1,hl i⟩⟩
  have right := ih ((F.erase i).filter fun j => ¬side i (l j))
    (Finset.ssubset_of_subset_of_ssubset (filter_subset _ _) (erase_ssubset hi))
    (W.filter fun v => ¬side i v) ⟨r i,mem_filter.mpr ⟨(ends i hi).2,hr i⟩⟩
  specialize left (by
    intro j hj
    obtain ⟨hj',hside⟩ := mem_filter.mp hj
    obtain ⟨hne,hm⟩ := mem_erase.mp hj'
    exact ⟨mem_filter.mpr ⟨(ends j hm).1,hside⟩,
      mem_filter.mpr ⟨(ends j hm).2,(hcut i j hne.symm (hmin j hm)).mp hside⟩⟩)
  specialize right (by
    intro j hj
    obtain ⟨hj',hside⟩ := mem_filter.mp hj
    obtain ⟨hne,hm⟩ := mem_erase.mp hj'
    exact ⟨mem_filter.mpr ⟨(ends j hm).1,hside⟩,
      mem_filter.mpr ⟨(ends j hm).2,mt (hcut i j hne.symm (hmin j hm)).mpr hside⟩⟩)
  have hF := card_filter_add_card_filter_not (s := F.erase i) (fun j => side i (l j))
  have hW := card_filter_add_card_filter_not (s := W) (side i)
  have hcard := card_erase_add_one hi
  omega

/-- At most one less edge than vertices, including parallel edges
as distinct indices. The rank controls which edges a cut must avoid. -/
theorem forest_bound [Fintype E] [Fintype V] [Nonempty V]
    (l r : E → V) (rank : E → ℕ)
    (side : E → V → Prop)
    (hl : ∀ i, side i (l i)) (hr : ∀ i, ¬side i (r i))
    (hcut : ∀ i j, i ≠ j → rank i ≤ rank j → (side i (l j) ↔ side i (r j))) :
    Fintype.card E + 1 ≤ Fintype.card V := by
  simpa only [card_univ] using split_forest l r rank side hl hr hcut univ univ
    univ_nonempty (fun _ _ => ⟨mem_univ _,mem_univ _⟩)

end Forest

variable {V : Type*}

/-- Keep only the edges with both endpoints still present. -/
def remaining (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ A ∧ b ∈ A
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

theorem remaining_mono (G : SimpleGraph V) {A B : Finset V} (h : A ⊆ B) :
    remaining G A ≤ remaining G B :=
  fun _ _ he => ⟨he.1,h he.2.1,h he.2.2⟩

variable [DecidableEq V]

/-- If v is reachable from a after deleting u, v has a neighbor in the
component of a after deleting both. -/
theorem neighbor_of_reachable (G : SimpleGraph V) (L : Finset V) {a v : V}
    (ha : a ∈ L.erase v) (h : (remaining G L).Reachable a v) :
    ∃ b ∈ L.erase v, G.Adj v b ∧ (remaining G (L.erase v)).Reachable a b := by
  let M := remaining G (L.erase v)
  let S : Set V := {z | z ∈ L.erase v ∧ M.Reachable a z}
  have h0 : a ∈ S := ⟨ha,SimpleGraph.Reachable.refl _⟩
  have h1 : v ∉ S := fun h => (mem_erase.mp h.1).1 rfl
  obtain ⟨p⟩ := h
  obtain ⟨d,-,hf,ht⟩ := p.exists_boundary_dart S h0 h1
  have heq : d.snd = v := by
    by_contra hn
    have hn' := mem_erase.mpr ⟨hn,d.adj.2.2⟩
    have hadj : M.Adj d.fst d.snd := ⟨d.adj.1,hf.1,hn'⟩
    exact ht ⟨hn',hf.2.trans hadj.reachable⟩
  exact ⟨d.fst,hf.1,heq ▸ d.adj.1.symm,hf.2⟩

/-- The component reached from a after the two specified deletions.
L already omits u. -/
def component (G : SimpleGraph V) (L : Finset V) (v a : V) : Finset V :=
  (L.erase v).filter fun b => (remaining G (L.erase v)).Reachable a b

theorem mem_component {G : SimpleGraph V} {L : Finset V} {v a b : V} :
    b ∈ component G L v a ↔ b ∈ L.erase v ∧ (remaining G (L.erase v)).Reachable a b :=
  mem_filter

/-- A fast choice obeys the eligibility threshold even at the largest
excess permitted for a slow neighbor. -/
theorem fast (z b e f : ℝ) (hz : 0 ≤ z) (hl : z + b ≤ 0.8)
    (he : e ≤ 0.2) (hf : f ≤ 58) :
    0.2 ≤ 1 - z - b ∧ 0.006 * (1 + 2*b + (e+f)/2) ≤ 1 - z - b := by
  constructor <;> linarith


variable [Fintype V] {C D E : Type*}

/-- When the preferred component is B the cost b excludes the mate v. -/
def outside (mass : V → V → ℝ) (extra : V → ℝ) (u v : V) (B : Finset V) : ℝ :=
  extra u + ∑ w ∈ ((insert u B)ᶜ : Finset V).erase v, mass u w

theorem outside_le {mass : V → V → ℝ} {extra : V → ℝ} {u v : V} {A B : Finset V}
    (hz : ∀ w, 0 ≤ mass u w) (h : A.erase u ⊆ B) (hvu : v ≠ u) (hv : v ∉ B) :
    mass u v + outside mass extra u v B ≤ extra u + ∑ w ∈ Aᶜ, mass u w := by
  have hs : (insert u B)ᶜ ⊆ Aᶜ := by
    intro w hw
    apply mem_compl.mpr
    intro ha
    apply mem_compl.mp hw
    by_cases hu : w = u
    · exact mem_insert.mpr (.inl hu)
    · exact mem_insert.mpr (.inr (h (mem_erase.mpr ⟨hu,ha⟩)))
  have hm : v ∈ (insert u B)ᶜ := mem_compl.mpr (by simp [hvu,hv])
  unfold outside
  rw [add_comm (mass u v), add_assoc, sum_erase_add _ _ hm]
  exact add_le_add_right (sum_le_sum_of_subset_of_nonneg hs (fun w _ _ => hz w)) _

/-- C indexes surviving components, D the removed or discarded vertices,
and E the exposed labels. Rank zero means an original articulation.
For positive rank, live i is the graph just before the slow removal
incident to label i. Only priority for that particular pair is needed. -/
structure Data (V C D E : Type*) [Fintype V] [DecidableEq V] where
  G : SimpleGraph V
  part : C → Finset V
  d : D → V
  left : E → C
  right : E → D
  u : E → V
  anchor : E → V
  rank : E → ℕ
  live : E → Finset V
  inj : Function.Injective u
  inside : ∀ i, u i ∈ part (left i)
  absent : ∀ j c, d j ∉ part c
  incident : ∀ i, G.Adj (u i) (d (right i))
  anchor_mem : ∀ i, anchor i ∈ (part (left i)).erase (u i)
  anchor_adj : ∀ i, G.Adj (u i) (anchor i)
  present : ∀ i c, part c ⊆ live i
  survive : ∀ i j, rank i ≤ rank j → d (right j) ∈ live i
  nonart : ∀ i c a b, a ∈ (part c).erase (u i) → b ∈ (part c).erase (u i) →
    (remaining G ((part c).erase (u i))).Reachable a b
  art : ∀ i, rank i = 0 →
    ¬(remaining G ((live i).erase (u i))).Reachable (anchor i) (d (right i))
  mass : V → V → ℝ
  b : V → V → Finset V → ℝ
  excess : V → ℝ
  nn : ∀ a b, 0 ≤ mass a b
  low : ∀ i, excess (u i) ≤ 0.2
  slow : ∀ i, 0 < rank i → excess (d (right i)) ≤ 58
  missing : ∀ i B, (part (left i)).erase (u i) ⊆ B → d (right i) ∉ B →
    mass (u i) (d (right i)) + b (u i) (d (right i)) B ≤ 0.8
  priority : ∀ i, 0 < rank i →
    let v := d (right i)
    let B := component G ((live i).erase (u i)) v (anchor i)
    let b := b (u i) v B
    let z := mass (u i) v
    (∃ w ∈ B, G.Adj v w) →
    0.006 * (1 + 2*b + (excess (u i) + excess v)/2) ≤ 1 - z - b →
    1 - z - b < 0.2

namespace Data
variable (a : Data V C D E)

private theorem vertex_ne (i : E) (j : D) : a.d j ≠ a.u i := by
  intro h
  apply a.absent j (a.left i)
  rw [h]
  exact a.inside i

private theorem part_live (i : E) (c : C) :
    (a.part c).erase (a.u i) ⊆ (a.live i).erase (a.u i) := by
  intro w hw
  exact mem_erase.mpr ⟨(mem_erase.mp hw).1,a.present i c (mem_erase.mp hw).2⟩

/-- The separated ends of each exposed edge. In the slow case a path
between the ends would give a fast eligible choice at this step. -/
theorem separated (i : E) :
    ¬(remaining a.G ((a.live i).erase (a.u i))).Reachable
      (a.anchor i) (a.d (a.right i)) := by
  rcases Nat.eq_zero_or_pos (a.rank i) with h | h
  · exact a.art i h
  intro hr
  let v := a.d (a.right i)
  let L := (a.live i).erase (a.u i)
  let B := component a.G L v (a.anchor i)
  have hs : (a.part (a.left i)).erase (a.u i) ⊆ L.erase v := by
    intro w hw
    refine mem_erase.mpr ⟨?_,a.part_live i _ hw⟩
    intro h'
    exact a.absent (a.right i) _ (h' ▸ (mem_erase.mp hw).2)
  have hb : (a.part (a.left i)).erase (a.u i) ⊆ B := by
    intro w hw
    refine mem_filter.mpr ⟨hs hw,?_⟩
    exact (a.nonart i _ _ _ (a.anchor_mem i) hw).mono (remaining_mono _ hs)
  have hv : v ∉ B := fun hm => (mem_erase.mp (mem_filter.mp hm).1).1 rfl
  have hl := a.missing i B hb hv
  obtain ⟨hk,hel⟩ := fast _ _ _ _ (a.nn _ _) hl (a.low i) (a.slow i h)
  obtain ⟨b,hm,hadj,hreach⟩ :=
    neighbor_of_reachable a.G L (hs (a.anchor_mem i)) hr
  exact (a.priority i h ⟨b,mem_filter.mpr ⟨hm,hreach⟩,hadj⟩ hel).not_ge hk

/-- A cut determined by reachability from the anchor. -/
def side (i : E) : C ⊕ D → Prop :=
  let hit := (remaining a.G ((a.live i).erase (a.u i))).Reachable (a.anchor i)
  Sum.elim (fun c => ∃ w ∈ (a.part c).erase (a.u i), hit w) (fun j => hit (a.d j))

theorem side_iff (i j : E) (hne : i ≠ j) (hr : a.rank i ≤ a.rank j) :
    a.side i (.inl (a.left j)) ↔ a.side i (.inr (a.right j)) := by
  have hmem : a.u j ∈ (a.part (a.left j)).erase (a.u i) :=
    mem_erase.mpr ⟨fun h => hne (a.inj h.symm),a.inside j⟩
  have hadj : (remaining a.G ((a.live i).erase (a.u i))).Adj
      (a.u j) (a.d (a.right j)) :=
    ⟨a.incident j,a.part_live i _ hmem,mem_erase.mpr ⟨a.vertex_ne i _,a.survive i j hr⟩⟩
  constructor
  · rintro ⟨w,hw,hreach⟩
    have hstep := (a.nonart i _ w _ hw hmem).mono (remaining_mono _ (a.part_live i _))
    exact hreach.trans (hstep.trans hadj.reachable)
  · intro hreach
    exact ⟨a.u j,hmem,SimpleGraph.Reachable.trans hreach hadj.symm.reachable⟩

variable [Fintype C] [Fintype D] [Fintype E] [Nonempty C]

include a in
theorem count : Fintype.card E + 1 ≤ Fintype.card C + Fintype.card D := by
  rw [← Fintype.card_sum]
  exact forest_bound (fun i => Sum.inl (a.left i)) (fun i => Sum.inr (a.right i))
    a.rank a.side (fun i => ⟨a.anchor i,a.anchor_mem i,SimpleGraph.Reachable.refl _⟩)
    a.separated a.side_iff

include a in
/-- Equation (20), before substituting the component deficit from (19). -/
theorem forest {R c : ℝ} (hR : (Fintype.card D : ℝ) ≤ R)
    (hc : (Fintype.card C : ℝ) - 1 ≤ c) :
    (Fintype.card E : ℝ) ≤ R + c := by
  have h : (Fintype.card E : ℝ) + 1 ≤ Fintype.card C + (Fintype.card D : ℝ) := by
    exact_mod_cast a.count
  linarith

end Data
end RecursiveTSP.Price.Exposure
