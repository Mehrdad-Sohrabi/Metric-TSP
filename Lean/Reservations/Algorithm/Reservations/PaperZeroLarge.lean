import Reservations.PaperZeroSum

/-!
# The type-zero cut inequality for three or more endpoints

Apply the incidence count and sparsity to the nonisolated subgraph.
The three-vertex exception uses the even number of directed incidences.
For three and four vertices the spare twelfth at the opposite endpoint
covers all excess beyond one quarter.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} (T : ZeroData Z)
    {j k M : J} {r : J × Bool} {K N S : Finset J}

theorem count_even (D : System I J A) (K : Finset J) :
    ∃ t : ℕ, incidences D K = 2 * (t:ℝ) := by
  induction K using Finset.induction_on with
  | empty => exact ⟨0,by simp [incidences]⟩
  | @insert i K off ih =>
    obtain ⟨t,h⟩ := ih
    refine ⟨t+(K.filter (adj D i)).card,?_⟩
    have dis : Disjoint K {i} := disjoint_singleton_right.mpr off
    have g := incidences_union (D:=D) dis
    have u : K ∪ {i} = insert i K := by ext; simp [or_comm]
    have s : incidences D {i} = 0 := by simp [incidences,degree,ind_zeroP (not_loop D i)]
    rw [u,h,s,sum_singleton,degree,sum_ind] at g
    rw [g,Nat.cast_add]
    ring

theorem small_even (sp : SparseMarked D) (a : atTop D M K)
    (lo : 3 ≤ K.card) (hi : K.card ≤ 4) :
    incidences D K ≤ 4 * ((K.card:ℝ)-2) := by
  have sparse := sp M K a (by omega)
  obtain ⟨t,h⟩ := count_even D K
  rw [h] at sparse
  have bd : 2*t + 4 ≤ 3*K.card := by exact_mod_cast sparse
  have ht : 2*t + 8 ≤ 4*K.card := by omega
  have h' : 2*(t:ℝ) + 8 ≤ 4*(K.card:ℝ) := by exact_mod_cast ht
  linarith only [h,h']

theorem seen_double (z : ∀ j ∈ K,zeroOwner D j) (top : atTop D M K)
    (has : ∃ j ∈ K,doubleSide D j) : 1 ≤ ∑ j ∈ outer D M K,ind (D.Double j) := by
  obtain ⟨j,hj,k,⟨r,e⟩,d⟩ := has
  have t : touched D K k := ⟨fun p => p.1 (D.double_repr k d),j,hj,r,(siteEdge_symm _ _ _ _).mp e⟩
  have a := touch_mem z top t
  rw [←ind_oneP d]
  exact single_le_sum (fun _ _ => ind_nonneg _) a

theorem core_gaps (D : System I J A) (K : Finset J) :
    isolated D K = 0 ∨ 1 ≤ isolated D K := by
  by_cases h : (core D K).card = K.card
  · left
    rw [isolated,h,sub_self]
  right
  have u : (core D K).card ≤ K.card := card_le_card (filter_subset _ _)
  rw [isolated,le_sub_iff_add_le]
  exact_mod_cast (show 1+(core D K).card ≤ K.card by omega)

theorem uncapped (reg : D.Regular) (hh : D.Distinct) (H : T.Edges)
    (z : ∀ j ∈ K,zeroOwner D j) : T.adjustedSum K ≤ incidences D K * (4/3) :=
  T.sum_bound fun _ hj _ hk e => (T.pair_bound reg hh H (z _ hj) (z _ hk) e).1

theorem controlled (reg : D.Regular) (hh : D.Distinct) (H : T.Edges)
    (z : ∀ j ∈ K,zeroOwner D j) (none : ¬∃ j ∈ K,doubleSide D j) :
    T.adjustedSum K ≤ incidences D K * (24/19) :=
  T.sum_bound fun j hj k hk e => (T.pair_bound reg hh H (z _ hj) (z _ hk) e).2.1
    (fun h => none ⟨j,hj,h⟩) (fun h => none ⟨k,hk,h⟩)

theorem majorize (reg : D.Regular) (hh : D.Distinct) (H : T.Edges)
    (sp : SparseMarked D) (z : ∀ j ∈ K,zeroOwner D j) (a : atTop D M K) (n : 3 ≤ K.card) :
    T.adjustedSum K + isolated D K / 5 + 2 ≤
    incidences D K + K.card + (∑ j ∈ outer D M K,ind (D.Double j)) + T.boosts K / 6 := by
  have sparse := core_sparse sp a
  have q := iso_nonneg D K
  have qq : isolated D K ≤ (K.card:ℝ) := sub_le_self _ (Nat.cast_nonneg _)
  have bonus : 0 ≤ T.boosts K := sum_nonneg fun _ _ => ind_nonneg _
  have d : 0 ≤ ∑ j ∈ outer D M K,ind (D.Double j) := sum_nonneg fun _ _ => ind_nonneg _
  have nn : 3 ≤ (K.card:ℝ) := by exact_mod_cast n
  have cap := T.uncapped reg hh H z
  rcases sparse with clear|sparse
  · linarith only [clear,qq,nn,cap,d,bonus]
  by_cases yes : ∃ j ∈ K,doubleSide D j
  · linarith only [seen_double z a yes,cap,sparse,bonus,q]
  have b := T.controlled reg hh H z yes
  by_cases big : 5 ≤ K.card
  · have five : 5 ≤ (K.card:ℝ) := by exact_mod_cast big
    linarith only [q,sparse,b,d,bonus,five]
  have four : K.card ≤ 4 := by omega
  have f : (K.card:ℝ) ≤ 4 := by exact_mod_cast four
  rcases core_gaps D K with zero|many
  · have even := small_even sp a n four
    rcases T.big_or_spare reg hh H z with p|p
    · linarith only [even,zero,p,d,bonus]
    linarith only [even,zero,p,b,d,f]
  linarith only [many,sparse,b,d,bonus,nn]

theorem large (reg : D.Regular) (hh : D.Distinct) (ex : TopExclusion D)
    (ready : T.Ready) (H : T.Edges) (sp : SparseMarked D) (pv : SparsePivots D)
    (z : ∀ j ∈ K,zeroOwner D j) (a : atTop D M K) (n : 3 ≤ K.card) :
    T.internal K + ∑ j,T.net K j ≤ ∑ k ∈ K,T.room k := by
  linarith only [T.count reg hh ex ready pv z a,T.shifts H z,T.adjusted_tally K,
    T.majorize reg hh H sp z a n]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.large
