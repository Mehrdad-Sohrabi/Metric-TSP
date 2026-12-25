import Reservations.PaperZeroExcess

/-!
# Summing the contributions from isolated vertices and spare neighbors
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} (T : ZeroData Z)
    {j k M : J} {r : J × Bool} {K N S : Finset J}

def boosts (K : Finset J) := ∑ j ∈ K,ind (T.extra j)
def levies (K : Finset J) := ∑ j ∈ K,∑ k ∈ K,T.shiftCost j k
def adjustedSum (K : Finset J) := ∑ j ∈ K,∑ k ∈ K,T.adjusted j k
def isolated (D : System I J A) (K : Finset J) : ℝ := K.card - ((core D K).card : ℝ)

theorem iso_nonneg (D : System I J A) (K : Finset J) : 0 ≤ isolated D K :=
  sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))

theorem degree_nonneg (D : System I J A) (K : Finset J) (j : J) : 0 ≤ degree D K j :=
  sum_nonneg fun _ _ => ind_nonneg _

theorem degree_zero (off : j ∉ core D K) (inK : j ∈ K) : degree D K j = 0 :=
  sum_eq_zero fun k hk => ind_zeroP (fun a => off (mem_filter.mpr ⟨inK,k,hk,a⟩))

theorem incidences_core (D : System I J A) (K : Finset J) :
    incidences D K = incidences D (core D K) := by
  have sub : core D K ⊆ K := filter_subset _ _
  unfold incidences
  rw [←sum_subset sub (fun j hj off => degree_zero off hj)]
  refine sum_congr rfl fun j hj => ?_
  exact (sum_subset sub fun k hk no => ind_zeroP (fun a =>
    no (mem_filter.mpr ⟨hk,j,sub hj,adj_symm a⟩))).symm

theorem core_sparse (sp : SparseMarked D) (a : atTop D M K) :
    incidences D K = 0 ∨ incidences D K + 4 ≤ 3 * (K.card - isolated D K) := by
  by_cases non : (core D K).Nonempty
  · obtain ⟨j,hj⟩ := non
    obtain ⟨inK,k,hk,e⟩ := mem_filter.mp hj
    have hk' : k ∈ core D K := mem_filter.mpr ⟨hk,j,inK,adj_symm e⟩
    have ne : j ≠ k := fun eq => not_loop D _ (eq ▸ e)
    have two : 2 ≤ (core D K).card := by
      have p := card_le_card (show ({j,k}:Finset J) ⊆ core D K by
        simp [Finset.insert_subset_iff,hj,hk'])
      simpa [ne] using p
    right
    rw [incidences_core,isolated,sub_sub_cancel]
    exact sp M _ (fun i hi => a _ (mem_filter.mp hi).1) two
  left
  rw [incidences_core,not_nonempty_iff_eq_empty.mp non]
  simp [incidences]

theorem sum_ind (K : Finset J) (p : J → Prop) [DecidablePred p] :
    ∑ j ∈ K,ind (p j) = ((K.filter p).card : ℝ) := by
  have g (j : J) : ind (p j) = if p j then 1 else 0 := by by_cases h : p j <;> simp [h,ind]
  simp only [g]
  rw [← sum_filter]
  simp

theorem sum_jump (H : T.Edges) (z : ∀ j ∈ K,zeroOwner D j) (hj : j ∈ K) :
    (∑ k ∈ K,ind (T.jump j k)) ≤ 2 := by
  rw [sum_ind]
  have sub : (K.filter (T.jump j)) ⊆ univ.filter (fun k => zeroOwner D k ∧ T.jump j k) := by
    intro k hk
    obtain ⟨a,b⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_univ _,z k a,b⟩
  exact_mod_cast (card_le_card sub).trans (H.eCount j (z _ hj))

theorem local_shift (H : T.Edges) (z : ∀ j ∈ K,zeroOwner D j) (hj : j ∈ K) :
    2 - (1-ind (j ∈ core D K))/10 + ind (T.extra j)/12 ≤
    T.room j + ∑ k ∈ K,T.shiftCost j k := by
  have h : (∑ k ∈ K,T.shiftCost j k) =
      degree D K j * T.penalty j - (∑ k ∈ K,ind (T.jump j k))/4 := by
    simp only [degree,shiftCost,sum_sub_distrib,←sum_mul,←Finset.sum_div]
  rw [h]
  have a := ind_le_one (j ∈ core D K)
  have b := ind_le_one (T.extra j)
  have nn : 0 ≤ degree D K j*T.penalty j :=
    mul_nonneg (degree_nonneg _ _ _) (le_max_right _ _)
  by_cases t : T.room j = 8/3
  · linarith only [t,T.sum_jump H z hj,a,b,nn]
  have no : (∑ k ∈ K,ind (T.jump j k)) = 0 := sum_eq_zero fun k _ =>
    ind_zeroP (fun u => t u.2.1)
  by_cases bonus : T.extra j
  · unfold extra at bonus
    linarith only [bonus,no,nn,a,b]
  rw [ind_zeroP bonus]
  by_cases active : j ∈ core D K
  · obtain ⟨_,k,hk,e⟩ := mem_filter.mp active
    have d := mul_le_mul_of_nonneg_right (degree_one hk e) (show 0 ≤ T.penalty j from le_max_right _ _)
    have r : 2-T.room j ≤ T.penalty j := le_max_left _ _
    linarith only [d,r,no,a]
  rw [ind_zeroP active]
  linarith only [T.cap_min H (z _ hj),nn,no]

theorem shifts (H : T.Edges) (z : ∀ j ∈ K,zeroOwner D j) :
    2*K.card - isolated D K/10 + T.boosts K/12 ≤ (∑ j ∈ K,T.room j) + T.levies K := by
  have p := sum_le_sum fun j hj => T.local_shift H z hj
  have f : (∑ j ∈ K,ind (j ∈ core D K)) = ((core D K).card : ℝ) := by
    rw [sum_ind,filter_mem_eq_inter,inter_eq_right.mpr (show core D K ⊆ K from filter_subset _ _)]
  simp only [sum_add_distrib,sum_sub_distrib,←Finset.sum_div,f,sum_const,nsmul_eq_mul] at p
  unfold isolated boosts levies
  linarith only [p]

theorem adjusted_tally (K : Finset J) :
    T.adjustedSum K = 2*T.internal K + 2*T.levies K := by
  have flip : (∑ j ∈ K,∑ k ∈ K,T.shiftCost k j) = T.levies K := by
    rw [sum_comm]
    rfl
  simp only [adjustedSum,adjusted,internal,sum_add_distrib,←Finset.sum_div,flip]
  unfold levies
  ring

theorem sum_bound {u : ℝ} (h : ∀ j ∈ K,∀ k ∈ K,adj D j k → T.adjusted j k ≤ u) :
    T.adjustedSum K ≤ incidences D K * u := by
  unfold incidences adjustedSum
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [degree,sum_mul]
  refine sum_le_sum fun k hk => ?_
  by_cases e : adj D j k
  · rw [ind_oneP e,one_mul]
    exact h _ hj _ hk e
  rw [T.adjusted_off e,ind_zeroP e,zero_mul]

theorem big_or_spare (reg : D.Regular) (hh : D.Distinct)
    (H : T.Edges) (z : ∀ j ∈ K,zeroOwner D j) :
    T.adjustedSum K ≤ incidences D K * (5/4) ∨ 1 ≤ T.boosts K := by
  by_cases low : ∀ j ∈ K,∀ k ∈ K,adj D j k → T.adjusted j k ≤ 5/4
  · exact .inl (T.sum_bound low)
  push Not at low
  obtain ⟨j,hj,k,hk,e,gt⟩ := low
  have gain {w : J} (inK : w ∈ K) (b : T.extra w) : 1 ≤ T.boosts K := by
    rw [←ind_oneP b]
    exact single_le_sum (fun _ _ => ind_nonneg _) inK
  right
  exact ((T.pair_bound reg hh H (z _ hj) (z _ hk) e).2.2 gt).elim (gain hj) (gain hk)

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.shifts
