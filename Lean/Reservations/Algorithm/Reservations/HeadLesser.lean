import Reservations.HeadUncross
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Lesser shares at the ancestor

For two poles separated by the chosen edge, each nonzero lesser share
either uses half the flexible mass on Q or uses capacity between a
specified pole and Z. The split of the opposite cells is a consequence
of the original-cell condition on the descendant's witness.
-/

noncomputable section
namespace Reservations.Laminar.HeadTripod.Witness
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins SimpleGraph
open scoped Classical
set_option maxHeartbeats 450000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (root : Fin n)
  (K : Finset (Fin n) → Prop) (R : d.Region) (a b : Fin R.children.card)

local notation "𝕗" => portionAt (T := T) C L hc hK
local notation "𝕊" => active (T := T) hn C L hc hK root K R
local notation "𝕄" => lands (T := T) C L hc hK root
local notation "𝕂" => aboveKeep K R.P
local notation "𝕞" => amount (T := T) hn C L hc hK root 𝕂 R a b
local notation "𝔇" => observed (T := T) hn C L hc hK root K R
local notation "𝔊" => edgeGraph (C.tree R)
local notation "𝕕" => directions (T := T) hn C L hc hK root K R a b

theorem split_descendant {D I : Finset (Fin n)} (hD : D ⊆ R.P)
    (hi : admissible (d := d) hn root K D I) (i : Rows C) (h : i ∈ 𝕊) :
    opposite C i ⊆ I \ R.P ∨ opposite C i ⊆ (R.P ∪ I)ᶜ := by
  have ho : Disjoint (opposite C i) R.P :=
    (active_opp (T := T) hn C L hc hK root K R h).symm
  rcases hi.2.2 _ (sideOf_mem hn (paidAdj C i.1) (!i.2)) (ho.mono_right hD) with u|u
  · exact Or.inl fun _ h' => mem_sdiff.mpr ⟨u h',disjoint_left.mp ho h'⟩
  · refine Or.inr fun _ h' => mem_compl.mpr fun h'' => ?_
    exact (mem_union.mp h'').elim (disjoint_left.mp ho h')
      (fun v => mem_compl.mp (u h') (mem_union_right _ v))

theorem lesser_charge {v w : Fin R.children.card} (hvw : v ≠ w)
    (hv : v ∈ (𝔇).rem) (hw : w ∈ (𝔇).rem)
    (ha : ((𝔊).deleteEdges {s(a,b)}).Reachable a v)
    (hb : ((𝔊).deleteEdges {s(a,b)}).Reachable b w)
    {Q Z : Finset (Fin n)} (hd : Disjoint R.P Z)
    (split : ∀ i ∈ 𝕊, opposite C i ⊆ Q ∨ opposite C i ⊆ Z)
    {t : Fin R.children.card} (ht : t = v ∨ t = w) :
    (𝔇).matrix.lesser v w ≤ 𝕞 Q / 2 + pairSum x (R.kid t) Z := by
  let rise := fun i : Rows C => 𝕄 i (R.kid t)
  let B := (𝕊).filter fun i => opposite C i ⊆ Z
  let A := 𝕕 Q
  have subA : A ⊆ 𝕊 := dir_active (T := T) hn C L hc hK root K R a b Q
  have subB : B ⊆ 𝕊 := filter_subset _ _
  have cap : ∑ i ∈ B, rise i ≤ pairSum x (R.kid t) Z :=
    from_capacity_on (T := T) hn C L hc hK root K R subB
      (hd.mono_left (R.mem_children.mp (R.kid_mem t)).2) (fun _ h => (mem_filter.mp h).2)
  rw [amount_eq]
  refine le_trans ?_ (add_le_add le_rfl cap)
  change (∑ i ∈ 𝕊, min ((𝔇).matrix.share i v) ((𝔇).matrix.share i w)) ≤
    (∑ i ∈ A, 𝕄 i R.P)/2 + ∑ i ∈ B, rise i
  have eqA : ∑ i ∈ A, 𝕄 i R.P = ∑ i ∈ 𝕊, if i ∈ A then 𝕄 i R.P else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr subA]
  have eqB : ∑ i ∈ B, rise i = ∑ i ∈ 𝕊, if i ∈ B then rise i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr subB]
  rw [eqA,eqB,sum_div,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hm : 0 ≤ 𝕄 i R.P := (𝔇).matrix.mass_nn hi
  have hp : 0 ≤ rise i := massIn_nonneg (paidAdj C i.1)
    (commonW_nonneg (T := T) C L hc hK root i.1) root i.2 (R.kid t)
  have hnon : 0 ≤ (if i ∈ A then 𝕄 i R.P else 0)/2 :=
    div_nonneg (ite_nonneg hm le_rfl) (by norm_num)
  have hnon' : 0 ≤ if i ∈ B then rise i else 0 := ite_nonneg hp le_rfl
  by_cases hB : i ∈ B
  · rw [ite_eq_left hB]
    refine le_trans ?_ (le_add_of_nonneg_left hnon)
    rcases ht with rfl|rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  by_cases hpos : 0 < min ((𝔇).matrix.share i v) ((𝔇).matrix.share i w)
  · obtain ⟨h1,h2⟩ := lt_min_iff.mp hpos
    have hf : (𝔇).flex 𝔊 a b i := by
      have hb' : ((𝔊).deleteEdges {s(b,a)}).Reachable b w := by
        rw [Sym2.eq_swap]
        exact hb
      exact ⟨(𝔇).side_pos 𝔊 hi ha h1,(𝔇).side_pos 𝔊 hi hb' h2⟩
    have hiA : i ∈ A := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp hi).2,(observed_flag (T := T) hn C L hc hK root K R a b i).mp hf⟩,
      (split i hi).resolve_right (fun h => hB (mem_filter.mpr ⟨hi,h⟩))⟩
    rw [ite_eq_left hiA]
    refine le_trans ?_ (le_add_of_nonneg_right hnon')
    have hsub : ({v,w} : Finset (Fin R.children.card)) ⊆ (𝔇).rem :=
      insert_subset hv (singleton_subset_iff.mpr hw)
    have hsum := (sum_le_sum_of_subset_of_nonneg (f := (𝔇).matrix.share i) hsub
      (fun _ hj _ => (𝔇).matrix.nonneg i hi _ hj)).trans ((𝔇).matrix.row i hi)
    rw [sum_pair hvw] at hsum
    change _ ≤ (𝔇).matrix.mass i / 2
    linarith only [hsum,min_le_left ((𝔇).matrix.share i v) ((𝔇).matrix.share i w),
      min_le_right ((𝔇).matrix.share i v) ((𝔇).matrix.share i w)]
  · exact (le_of_not_gt hpos).trans (add_nonneg hnon hnon')

end Reservations.Laminar.HeadTripod.Witness
