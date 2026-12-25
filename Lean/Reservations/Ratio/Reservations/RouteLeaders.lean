import Reservations.RouteHierarchy

/-! # A city pays once when ordinary children compete -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

namespace Contest

variable (F : Fin n → ℝ) {a b : Fin n} {Y : Finset (Piece n)}

def key (a : Fin n) := toLex (F a,a)
def winners (U : Piece n) := U.filter fun a => ∀ b ∈ U, key F b ≤ key F a
def dropped (R : Region d) (Y : Finset (Piece n)) :=
  Y.biUnion (winners F) \ winners F R.P

theorem subset (U) : winners F U ⊆ U := filter_subset _ _

theorem value (h : a ∈ winners F U) (hb : b ∈ U) : F b ≤ F a := by
  have k := (mem_filter.mp h).2 b hb
  exact (Prod.Lex.le_iff.mp k).elim (fun h => le_of_lt h) (fun h => le_of_eq h.1)

theorem shrink (h : a ∈ winners F U) (hv : a ∈ V) (hs : V ⊆ U) : a ∈ winners F V :=
  mem_filter.mpr ⟨hv,fun _ hb => (mem_filter.mp h).2 _ (hs hb)⟩

theorem scarce (U) : (winners F U).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  have he : key F a = key F b :=
    le_antisymm ((mem_filter.mp hb).2 a (subset F U ha)) ((mem_filter.mp ha).2 b (subset F U hb))
  exact congrArg (fun t => (ofLex t).2) he

theorem plenty (hu : U.Nonempty) : 1 ≤ (winners F U).card := by
  obtain ⟨a,ha,hh⟩ := U.exists_max_image (key F) hu
  exact card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,hh⟩⟩

theorem distinct (hy : Y ⊆ R.children) :
    (↑Y : Set _).PairwiseDisjoint (winners F) := by
  intro U hu V hv neq
  exact (R.children_disjoint (hy hu) (hy hv) neq).mono (subset F U) (subset F V)

theorem enough (hy : Y ⊆ R.children) : Y.card - 1 ≤ (dropped F R Y).card := by
  have hh : Y.card ≤ (Y.biUnion (winners F)).card := by
    rw [card_biUnion (distinct F hy)]
    simpa using sum_le_sum (s := Y) (fun U hu => plenty F (R.mem_children.mp (hy hu)).1.nonempty)
  exact (tsub_le_tsub hh (scarce F R.P)).trans (le_card_sdiff _ _)

theorem belongs (hy : Y ⊆ R.children) (ha : a ∈ dropped F R Y) : a ∈ R.P := by
  obtain ⟨U,hu,ha'⟩ := mem_biUnion.mp (mem_sdiff.mp ha).1
  exact (R.mem_children.mp (hy hu)).2 (subset F _ ha')

theorem once {Z : Finset (Piece n)} (hy : Y ⊆ R.children) (hz : Z ⊆ S.children)
    (hne : R ≠ S) (hle : R.level ≤ S.level) : Disjoint (dropped F R Y) (dropped F S Z) := by
  refine disjoint_left.mpr fun a ha hb => ?_
  have hP := belongs F hy ha
  rcases hle.eq_or_lt with eq|lt
  · exact disjoint_left.mp (Region.disjoint eq hne) hP (belongs F hz hb)
  obtain ⟨V,hv,ht⟩ := mem_biUnion.mp (mem_sdiff.mp hb).1
  have sub := R.upper.mono (S.mem_children.mp (hz hv)).1 (by omega) hP (subset F V ht)
  exact (mem_sdiff.mp ha).2 (shrink F ht hP sub)

theorem count (Y : d.Region → Finset (Piece n)) (p : d.Region → ℝ)
    (hs : ∀ R, Y R ⊆ R.children) (hn : ∀ a, 0 ≤ F a)
    (ht : ∀ R, ∀ U ∈ Y R, ∃ a ∈ U, p R ≤ F a) :
    (∑ R, p R * ((Y R).card - 1 : ℕ)) ≤ ∑ a, F a := by
  let D : d.Region → Piece n := fun R => dropped F R (Y R)
  have hd : (↑(univ : Finset d.Region) : Set _).PairwiseDisjoint D := by
    intro R _ S _ h
    rcases le_total R.level S.level with le|le
    · exact once F (hs R) (hs S) h le
    exact (once F (hs S) (hs R) h.symm le).symm
  have loc (R : d.Region) : p R * ((Y R).card-1:ℕ) ≤ ∑ a ∈ D R, F a := by
    by_cases hp : 0 ≤ p R
    · refine le_trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (enough F (hs R))) hp) ?_
      rw [mul_comm,← nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro a ha
      obtain ⟨U,hu,hw⟩ := mem_biUnion.mp (mem_sdiff.mp ha).1
      obtain ⟨b,hb,hq⟩ := ht _ _ hu
      exact hq.trans (value F hw hb)
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (Nat.cast_nonneg _)).trans
      (sum_nonneg (fun _ _ => hn _))
  have h := sum_le_sum (s := univ) (fun R _ => loc R)
  rw [← sum_biUnion hd] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hn _))

end Contest

end Reservations.Bands
