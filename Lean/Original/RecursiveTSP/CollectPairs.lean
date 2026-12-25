import RecursiveTSP.BlockChoices
import RecursiveTSP.Discard

/-!
# Union of the assigned pairs and bridges

A pair of distinct endpoints belongs to at most one block. An ordinary
vertex belongs to only one block, so the two-edge payment remains valid
after all assignments are collected.
-/
noncomputable section
namespace RecursiveTSP.Price.Grid.Region.Schedule
open TSPGap Finset Classical Exposure

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  (q : Schedule R R.children) (D : Decomposition R.graph q.survive)

section Choice
variable (E : Finset (Shore n) → Finset (Shore n × Shore n))
  (hE : ∀ J ∈ D.blocks, q.Choices J (E J))

private def cyclic := D.blocks.filter fun J => J.card ≠ 2

private theorem same_block {J K : Finset (Shore n)} {U V : Shore n}
    (hJ : J ∈ D.blocks) (hK : K ∈ D.blocks) (hu : U ∈ J) (hv : V ∈ J)
    (hu' : U ∈ K) (hv' : V ∈ K) (hne : U ≠ V) : J = K :=
  by_contra fun h => hne (card_le_one.mp (D.meet J hJ K hK h) U
    (mem_inter.mpr ⟨hu,hu'⟩) V (mem_inter.mpr ⟨hv,hv'⟩))

include hE in
private theorem choices_count :
    (q.survive.card : ℝ) - q.pieces.card ≤
      (D.blocks.biUnion E).card + 2 * q.tr D + q.h D := by
  have hd : (↑D.blocks : Set (Finset (Shore n))).PairwiseDisjoint E := by
    intro J hJ K hK hne
    refine disjoint_left.mpr fun p hj hk => ?_
    obtain ⟨hu,hv,h⟩ := (hE J hJ).ends p hj
    obtain ⟨hu',hv',_⟩ := (hE K hK).ends p hk
    exact hne (q.same_block D hJ hK hu hv hu' hv' h.ne)
  have hh : (∑ J ∈ D.blocks,  if q.short J then 1 else 0) = q.h D := by
    simp only [Schedule.h,sum_boole,Nat.cast_id]
  have hl := sum_le_sum fun J hJ => (hE J hJ).count
  rw [sum_add_distrib,sum_add_distrib,← card_biUnion hd,← mul_sum,hh] at hl
  have ha : q.survive.card ≤ (D.blocks.biUnion E).card + 2 * q.tr D + q.h D + q.pieces.card := by
    rw [← D.rank]
    exact Nat.add_le_add_right hl _
  rw [sub_le_iff_le_add]
  exact_mod_cast ha

def collect (hx : x ∈ subtourLP n) : q.Candidates q.Y where
  pairs := D.blocks.biUnion E
  assigned := (q.cyclic D).biUnion E
  sub := by
    intro p hp
    obtain ⟨J,hj,hp⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨J,(mem_filter.mp hj).1,hp⟩
  live := by
    intro p hp
    obtain ⟨J,hj,he⟩ := mem_biUnion.mp hp
    obtain ⟨hu,hv,ha⟩ := (hE J hj).ends _ he
    exact ⟨D.sub J hj hu,D.sub J hj hv,ha⟩
  orient := by
    intro p hp hp'
    obtain ⟨J,hj,he⟩ := mem_biUnion.mp hp
    obtain ⟨K,hk,he'⟩ := mem_biUnion.mp hp'
    obtain ⟨hu,hv,h⟩ := (hE J hj).ends p he
    obtain ⟨hv',hu',_⟩ := (hE K hk).ends p.swap he'
    obtain rfl := q.same_block D hj hk hu hv hu' hv' h.ne
    exact (hE J hj).orient p he he'
  ordinary := by
    intro p hp
    obtain ⟨J,hj,he⟩ := mem_biUnion.mp hp
    obtain ⟨hj,hne⟩ := mem_filter.mp hj
    have hb := (D.cases J hj).resolve_left (fun h => hne h.1)
    obtain ⟨ho,hv⟩ := (hE J hj).ordinary hne p he
    have hu := ((hE J hj).ends p he).1
    obtain ⟨hy,h₁,h₂⟩ := q.ordinary_data ho
    have est := q.ordinary_estimate hx (D.sub J hj) hb hu
      (q.ordinary_neighbors D hj hu ho) h₁ h₂ hv
    exact ⟨hy,h₂,est.2.le,est.1.le⟩
  double := by
    intro U V W hv hw hne
    obtain ⟨J,hj,he⟩ := mem_biUnion.mp hv
    obtain ⟨K,hk,he'⟩ := mem_biUnion.mp hw
    obtain ⟨hj,hc⟩ := mem_filter.mp hj
    obtain ⟨hk,_⟩ := mem_filter.mp hk
    have ho : U ∈ q.ordinary := ((hE J hj).ordinary hc _ he).1
    obtain rfl := q.ordinary_unique D hj hk ((hE J hj).ends _ he).1 ((hE K hk).ends _ he').1 ho
    exact (hE J hj).double hc U V W he he' hne
  bridges := by
    intro i j hp hn
    obtain ⟨J,hj,he⟩ := mem_biUnion.mp hp
    have htwo : J.card = 2 := by_contra fun h =>
      hn (mem_biUnion.mpr ⟨J,mem_filter.mpr ⟨hj,h⟩,he⟩)
    obtain ⟨hu,hv,ha⟩ := (hE J hj).ends _ he
    exact q.bridge_of_delete (D.bridge J hj htwo _ hu _ hv ha)

end Choice

theorem candidates_data (hx : x ∈ subtourLP n) :
    ∃ a : q.Candidates q.Y, (q.survive.card : ℝ) - q.pieces.card ≤
      a.pairs.card + 2 * q.tr D + q.h D := by
  have pick (J : Finset (Shore n)) : ∃ E, J ∈ D.blocks → q.Choices J E := by
    by_cases hj : J ∈ D.blocks
    · obtain ⟨E,hE⟩ := q.choices D hx hj
      exact ⟨E,fun _ => hE⟩
    · exact ⟨∅,fun h => (hj h).elim⟩
  choose E hE using pick
  exact ⟨q.collect D E hE hx,q.choices_count D E hE⟩

end RecursiveTSP.Price.Grid.Region.Schedule
