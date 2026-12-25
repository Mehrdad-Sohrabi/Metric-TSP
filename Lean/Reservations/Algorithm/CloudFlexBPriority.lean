import CloudFlexBCompare
import Reservations.CloudJointTrees

/-!
# Four priority requirements in a single forest

First span the prescribed links. Next complete their heavy forest
in decreasing order of LP capacity. Finally complete the residual
forest in decreasing order of capacity.
-/
noncomputable section
namespace Reservations.Paper.Basis
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Paths.Graphic
set_option maxHeartbeats 1600000
set_option maxRecDepth 8400
variable {m : ℕ} {F T B I G Y : Labels m} {z : Vec m}

def levels (F I G : Labels m) (z : Vec m) :=
  insert I (F.image fun e => I ∪ above G z (z e))

def stages (F G I : Labels m) (z : Vec m) := levels F I G z ∪ levels F G F z

lemma levels_mem (A : Labels m) : A ∈ levels F I G z ↔
    A = I ∨ ∃ e ∈ F, I ∪ above G z (z e) = A := by
  rw [levels,mem_insert,mem_image]

lemma first_level : I ∈ levels F I G z := mem_insert_self ..

lemma thresholds (hg : G ⊆ F) (I : Labels m) (z : Vec m) (t : ℝ) :
    I ∪ above G z t ∈ levels F I G z := by
  by_cases hn : (above G z t).Nonempty
  · obtain ⟨e,he,le⟩ := exists_min_image (above G z t) z hn
    obtain ⟨he',ht⟩ := mem_filter.mp he
    refine (levels_mem _).mpr (.inr ⟨e,hg he',?_⟩)
    apply congrArg (I ∪ ·)
    refine Subset.antisymm (above_mono G z ht) ?_
    exact fun f hf => mem_filter.mpr ⟨(mem_filter.mp hf).1,le f hf⟩
  rw [not_nonempty_iff_eq_empty.mp hn,union_empty]
  exact first_level

lemma within (hi : I ⊆ G) {A : Labels m} (ha : A ∈ levels F I G z) :
    I ⊆ A ∧ A ⊆ G := by
  rcases (levels_mem _).mp ha with rfl|⟨e,_,rfl⟩
  · exact ⟨Subset.rfl,hi⟩
  exact ⟨subset_union_left,union_subset hi (filter_subset _ _)⟩

lemma levels_chain (hi : I ⊆ G) : comparable (levels F I G z) := by
  intro A ha B hb
  rcases (levels_mem _).mp ha with rfl|⟨e,_,rfl⟩
  · exact .inl (within hi hb).1
  rcases (levels_mem _).mp hb with rfl|⟨f,_,rfl⟩
  · exact .inr subset_union_left
  rcases le_total (z e) (z f) with h|h
  · exact .inr (union_subset_union Subset.rfl (above_mono G z h))
  exact .inl (union_subset_union Subset.rfl (above_mono G z h))

lemma stages_chain (hg : G ⊆ F) (hi : I ⊆ G) : comparable (stages F G I z) := by
  intro A ha B hb
  rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
  · exact levels_chain hi _ ha _ hb
  · exact .inl ((within hi ha).2.trans (within hg hb).1)
  · exact .inr ((within hi hb).2.trans (within hg ha).1)
  exact levels_chain hg _ ha _ hb

lemma stages_sub (hg : G ⊆ F) (hi : I ⊆ G) :
    ∀ A ∈ stages F G I z, A ⊆ F := by
  intro A ha
  rcases mem_union.mp ha with ha|ha
  · exact (within hi ha).2.trans hg
  exact (within hg ha).2

structure Priority (T F G I : Labels m) (z : Vec m) : Prop where
  tree : Forest T F
  initial : spans T I
  heavy : spans T G
  caps : ∀ t, spans T (I ∪ above G z t)
  finish : ∀ t, spans T (G ∪ above F z t)

theorem from_stages (hg : G ⊆ F) (tree : Forest T F)
    (h : ∀ A ∈ stages F G I z, spans T A) : Priority T F G I z :=
  ⟨tree,h _ (mem_union_left _ first_level),h _ (mem_union_right _ first_level),
  fun t => h _ (mem_union_left _ (thresholds hg I z t)),
  fun t => h _ (mem_union_right _ (thresholds Subset.rfl G z t))⟩

theorem run (hf : F ⊆ TSPGap.edgeFinset m) (hg : G ⊆ F) (hi : I ⊆ G) (z : Vec m) :
    Priority (Scan.build (stages F G I z) F) F G I z :=
  let h := Scan.basis hf (stages_sub (z:=z) hg hi) (stages_chain hg hi)
  from_stages hg h.1 h.2

lemma restrict_spans (hf : F ⊆ TSPGap.edgeFinset m)
    (tree : Forest T F) (b : B ⊆ F) (hb : spans T B) {A : Labels m}
    (a : A ⊆ F) (ha : spans T A) : spans (T ∩ B) (A ∩ B) := by
  unfold spans
  rw [inter_assoc,inter_left_comm B,inter_self]
  exact common hf tree a b ha hb

lemma inter_levels (I G B : Labels m) (z : Vec m) (t : ℝ) :
    (I ∩ B) ∪ above (G ∩ B) z t = (I ∪ above G z t) ∩ B := by
  ext e
  simp only [mem_inter,mem_union,mem_filter,above]
  tauto

theorem Priority.restrict (h : Priority T F G I z)
    (hf : F ⊆ TSPGap.edgeFinset m) (hg : G ⊆ F) (hi : I ⊆ G)
    (b : B ⊆ F) (hb : spans T B) : Priority (T ∩ B) B (G ∩ B) (I ∩ B) z := by
  refine ⟨h.tree.restrict hb,restrict_spans hf h.tree b hb (hi.trans hg) h.initial,
    restrict_spans hf h.tree b hb hg h.heavy,?_,?_⟩
  · intro t
    rw [inter_levels]
    exact restrict_spans hf h.tree b hb ((union_subset hi (filter_subset _ _)).trans hg) (h.caps t)
  intro t
  have eq := inter_levels G F B z t
  rw [inter_eq_right.mpr b] at eq
  rw [eq]
  exact restrict_spans hf h.tree b hb (union_subset hg (filter_subset _ _)) (h.finish t)

theorem Priority.covers (h : Priority T F G I z)
    (hf : F ⊆ TSPGap.edgeFinset m) (hg : G ⊆ F)
    (nn : ∀ e ∈ F, 0 ≤ z e) : Covers T F (T ∩ G) z := by
  refine ⟨h.tree,inter_subset_left,?_⟩
  intro A ha keep
  have key := anchored hf h.tree Subset.rfl hg h.heavy nn h.finish ha keep
  rw [inter_eq_left.mpr h.tree.sub] at key
  exact key

theorem Priority.best (h : Priority T F G I z)
    (hf : F ⊆ TSPGap.edgeFinset m) (hg : G ⊆ F) (hi : I ⊆ G)
    (nn : ∀ e ∈ F, 0 ≤ z e) (other : Forest Y G) (keep : T ∩ I ⊆ Y) :
    (∑ e ∈ Y, z e) ≤ ∑ e ∈ T ∩ G, z e := by
  have key := anchored hf h.tree hg hi h.initial (fun e he => nn e (hg he)) h.caps other keep
  have sub : T ∩ I ⊆ T ∩ G := inter_subset_inter Subset.rfl hi
  rw [← sum_sdiff keep,← sum_sdiff sub]
  exact add_le_add key le_rfl

end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.run
#print axioms Reservations.Paper.Basis.Priority.restrict
#print axioms Reservations.Paper.Basis.Priority.covers
#print axioms Reservations.Paper.Basis.Priority.best

