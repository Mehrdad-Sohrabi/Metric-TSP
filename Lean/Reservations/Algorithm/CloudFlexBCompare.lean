import Reservations.PathOptimizedBases
import Reservations.PathRankBounds

/-!
# Restriction and optimization of one Kruskal scan

A single scan of the residual graph suffices. Restriction to each
block preserves every spanned priority class. Within a priority class
the sorted capacities maximize the sum subject to retaining the
already prescribed edges. The proof works in an arbitrary graphic
matroid and uses no enumeration of forests.
-/
noncomputable section
namespace Reservations.Paper.Basis
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Paths.Graphic
set_option maxHeartbeats 1900000
set_option maxRecDepth 8400
variable {m : ℕ} {F T A B I G Y : Labels m} {z : Vec m}

theorem dominated (hf : F ⊆ TSPGap.edgeFinset m)
    (tree : Forest T F) (sub : Y ⊆ F) (ind : (edgeGraph Y).IsAcyclic) : Y.card ≤ T.card := by
  obtain ⟨U,hU,le⟩ := Paths.Graphic.extend hf sub ind
  exact (card_le_card le).trans_eq (hU.equal_card tree hf)

theorem closed (hf : F ⊆ TSPGap.edgeFinset m)
    (tree : Forest T F) (sub : Y ⊆ F) (ind : (edgeGraph Y).IsAcyclic) (h : T ⊆ Y) :
    Y = T := (eq_of_subset_of_card_le h (dominated hf tree sub ind)).symm

theorem common (hf : F ⊆ TSPGap.edgeFinset m)
    (tree : Forest T F) (a : A ⊆ F) (b : B ⊆ F) (ha : spans T A) (hb : spans T B) :
    spans T (A ∩ B) := by
  have ab : A ∩ B ⊆ F := inter_subset_left.trans a
  obtain ⟨X,hX,keep⟩ := Paths.Graphic.extend (ab.trans hf)
    (show T ∩ (A ∩ B) ⊆ A ∩ B from inter_subset_right)
    (isAcyclic_of_subset inter_subset_left tree.acyclic)
  obtain ⟨M,hM,hkeep⟩ := Paths.Graphic.extend (b.trans hf)
    (hX.sub.trans inter_subset_right) hX.acyclic
  have swap := (tree.swap_basis hf b (tree.restrict hb) hM inter_subset_left).1
  let C := (M ∪ (T \ (T ∩ B))) ∩ A
  have contained : T ∩ A ⊆ C := by
    intro e he
    obtain ⟨et,ea⟩ := mem_inter.mp he
    refine mem_inter.mpr ⟨?_,ea⟩
    by_cases eb : e ∈ B
    · exact mem_union_left _ (hkeep (keep (mem_inter.mpr ⟨et,mem_inter.mpr ⟨ea,eb⟩⟩)))
    exact mem_union_right _ (mem_sdiff.mpr ⟨et,fun u => eb (mem_inter.mp u).2⟩)
  have eq : C = T ∩ A := closed (a.trans hf) (tree.restrict ha) inter_subset_right
    (isAcyclic_of_subset inter_subset_left swap.acyclic) contained
  have le : X ⊆ T ∩ (A ∩ B) := by
    intro e he
    have hC : e ∈ C := mem_inter.mpr
      ⟨mem_union_left _ (hkeep he),(mem_inter.mp (hX.sub he)).1⟩
    rw [eq] at hC
    exact mem_inter.mpr ⟨(mem_inter.mp hC).1,hX.sub he⟩
  unfold spans
  rw [Subset.antisymm keep le,hX.reach]

theorem anchored (hf : F ⊆ TSPGap.edgeFinset m)
    (tree : Forest T F) (sub : G ⊆ F) (i : I ⊆ G) (hi : spans T I)
    (nn : ∀ e ∈ G, 0 ≤ z e)
    (levels : ∀ t, spans T (I ∪ above G z t))
    (other : Forest Y G) (keep : T ∩ I ⊆ Y) :
    (∑ e ∈ Y \ (T ∩ I), z e) ≤ ∑ e ∈ (T ∩ G) \ (T ∩ I), z e := by
  have fixed : Y ∩ I = T ∩ I := closed (i.trans (sub.trans hf)) (tree.restrict hi)
    inter_subset_right (isAcyclic_of_subset inter_subset_left other.acyclic)
    (fun _ h => mem_inter.mpr ⟨keep h,(mem_inter.mp h).2⟩)
  refine order_stat _ _ z ?_ id monotone_id
    (fun e h => nn e (other.sub (mem_sdiff.mp h).1))
    (fun e h => nn e (mem_inter.mp (mem_sdiff.mp h).1).2)
  intro t
  let C := I ∪ above G z t
  have subC : C ⊆ F := (union_subset i (filter_subset _ _)).trans sub
  have bound : (Y ∩ C).card ≤ (T ∩ C).card := dominated (subC.trans hf) (tree.restrict (levels t))
    inter_subset_right (isAcyclic_of_subset inter_subset_left other.acyclic)
  have left : above (Y \ (T ∩ I)) z t = (Y ∩ C) \ (T ∩ I) := by
    ext e
    rw [← fixed]
    simp only [above,mem_filter,mem_sdiff,mem_inter,C,mem_union]
    by_cases hy : e ∈ Y
    · by_cases hi : e ∈ I <;> simp [hy,hi,other.sub hy]
    simp [hy]
  have right : above ((T ∩ G) \ (T ∩ I)) z t = (T ∩ C) \ (T ∩ I) := by
    ext e
    simp only [above,mem_filter,mem_sdiff,mem_inter,C,mem_union]
    by_cases ht : e ∈ T
    · by_cases hi : e ∈ I <;> simp [ht,hi]
    simp [ht]
  have l : T ∩ I ⊆ Y ∩ C := fun _ h => mem_inter.mpr
    ⟨keep h,mem_union_left _ (mem_inter.mp h).2⟩
  have r : T ∩ I ⊆ T ∩ C := inter_subset_inter Subset.rfl subset_union_left
  rw [left,right,card_sdiff_of_subset l,card_sdiff_of_subset r]
  exact Nat.cast_le.mpr (Nat.sub_le_sub_right bound _)

end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.common
#print axioms Reservations.Paper.Basis.anchored

