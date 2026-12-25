import Reservations.HeadDropDebit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Bounds for all pole counts in §8.4
The two-pole amount uses the lesser actual shares. For three poles
we retain half the largest excess of split mass over 1+e. This makes
the estimate valid before proving any additional retention property.
-/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset SimpleGraph
open scoped Classical
set_option maxHeartbeats 4400000
variable {I V : Type*} [Fintype V] (D : Cell I V) {G : SimpleGraph V}

def spill (G : SimpleGraph V) : ℝ :=
  (univ.filter fun p : V × V => G.Adj p.1 p.2).fold max 0
    (fun p => D.splitMass G p.1 p.2 - (1 + D.e))

theorem edge_bound (G : SimpleGraph V) (a b : V) (h : G.Adj a b) :
    D.splitMass G a b ≤ 1 + D.e + D.spill G := by
  rw [add_comm,← sub_le_iff_le_add]
  exact (le_fold_max _).mpr (.inr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,h⟩,le_rfl⟩)

theorem spill_zero (h : D.NoSplit G) : D.spill G = 0 := by
  refine le_antisymm ?_ ((le_fold_max _).mpr (.inl le_rfl))
  exact (fold_max_le _).mpr ⟨le_rfl,fun p hp => sub_nonpos.mpr (h _ _ (mem_filter.mp hp).2)⟩

theorem solo_spill (G : SimpleGraph V) {v u w : V}
    (hv : v ∈ D.rem) (hu : u ∈ D.rem) (hw : w ∈ D.rem)
    (hvuw : Isolates G v u w) :
    ∑ i ∈ D.live, (if 0 < D.share i v ∧ (0 < D.share i u ∨ 0 < D.share i w)
      then D.mass i else 0) ≤ 1 + D.e + D.spill G := by
  obtain ⟨a,b,hab,rv,ru,rw⟩ := hvuw
  refine le_trans ?_ (D.edge_bound G a b hab)
  refine sum_le_sum fun i hi => ?_
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact (h₂ ⟨⟨v,hv,rv,h₁.1⟩, h₁.2.elim (fun p => ⟨u,hu,ru,p⟩)
      (fun p => ⟨w,hw,rw,p⟩)⟩).elim
  · exact D.mass_nn hi
  · exact le_rfl

private theorem three_row_spill {a b c r m : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c)
    (hM : a + b + c ≤ m) (ha' : a ≤ r) (hb' : b ≤ r) (hc' : c ≤ r) :
    a + (b + c) - r ≤
      ((if 0 < a ∧ (0 < b ∨ 0 < c) then m else 0) +
       (if 0 < b ∧ (0 < a ∨ 0 < c) then m else 0)) / 4 + c / 2 := by
  split_ifs <;> grind

/-- **Three large children.** The theorem chooses the two splits in the actual
tree. Only half the maximum violation of rule (i) is required. -/
theorem three_spill (hc : G.Preconnected)
    (hk : 3 ≤ D.large.card) : D.loss ≤ D.debit + 3/2 * D.e + D.spill G / 2 := by
  obtain ⟨i,j,k,hi,hj,hk',hij,hik,hjk⟩ := two_lt_card_iff.mp hk
  obtain ⟨v,u,w,hvu,hvw,huw,hv,hu,hw,sv,su⟩ :=
    two_ends hc (p := fun v => v ∈ D.large) hij hik hjk hi hj hk'
  have hvr := D.large_sub hv
  have hur := D.large_sub hu
  have hwr := D.large_sub hw
  have ht : ({v,u,w} : Finset V) ⊆ D.rem := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hvr,hur,hwr⟩
  have cut := D.away_cut ht
  have fee := D.fee_subset ht
  have loss := D.away ht
  simp only [sum_insert (show v ∉ ({u,w} : Finset V) by simp [hvu,hvw]),
    sum_insert (show u ∉ ({w} : Finset V) by simp [huw]), sum_singleton] at cut fee loss
  rw [D.fee_large hv,D.fee_large hu,D.fee_large hw] at fee
  have first := D.solo_spill G hvr hur hwr sv
  have second := D.solo_spill G hur hvr hwr su
  have combined := sum_le_sum (s := D.live) fun i hi =>
    three_row_spill (D.nonneg i hi v hvr) (D.nonneg i hi u hur) (D.nonneg i hi w hwr)
      (m := D.mass i) (by
        have H := (sum_le_sum_of_subset_of_nonneg (f := D.share i) ht
          (fun _ hj _ => D.nonneg i hi _ hj)).trans (D.row i hi)
        simp only [sum_insert (show v ∉ ({u,w} : Finset V) by simp [hvu,hvw]),
          sum_insert (show u ∉ ({w} : Finset V) by simp [huw]), sum_singleton] at H
        rwa [add_assoc])
      (D.keep i hi v hvr) (D.keep i hi u hur) (D.keep i hi w hwr)
  rw [sum_add_distrib,← sum_div,← sum_div,sum_add_distrib] at combined
  have hwfee : (1-D.b w)/2 ≤ max 0 (1-D.b w) := by
    have A : 0 ≤ max 0 (1-D.b w) := le_max_left _ _
    have B : 1-D.b w ≤ max 0 (1-D.b w) := le_max_right _ _
    linarith
  linarith only [loss,cut,fee,combined,first,second,D.col w hwr,
    le_max_right (0:ℝ) (1-D.b v), le_max_right (0:ℝ) (1-D.b u), hwfee]


def pairAmount (j : V → ℝ) :=
  ((∑ a ∈ D.large, ∑ b ∈ D.large.erase a, D.lesser a b) / 2) -
    ∑ a ∈ D.large, min (1/2) (D.topDef a + j a)

omit [Fintype V] in
theorem pairAmount_eq (j : V → ℝ) {v w : V} (hvw : v ≠ w) (hl : D.large = {v,w}) :
    D.pairAmount j = D.lesser v w -
        (min (1/2) (D.topDef v + j v) + min (1/2) (D.topDef w + j w)) := by
  have h : D.lesser w v = D.lesser v w := sum_congr rfl fun i _ => min_comm _ _
  rw [pairAmount,hl,sum_pair hvw,sum_pair hvw]
  simp [hvw,Ne.symm hvw,h]

omit [Fintype V] in
theorem fee_le_extra (j : V → ℝ) (hj : ∀ v ∈ D.rem, 0 ≤ j v) :
    D.debit ≤ D.extraDebit j := by
  refine sum_le_sum fun v hv => ?_
  have hb := D.b_nn hv
  have h := hj v hv
  unfold fee extraFee topDef
  refine le_min (min_le_left _ _) (le_min ?_ ((min_le_right _ _).trans (le_add_of_nonneg_right h)))
  rcases le_total (D.b v) (1/2) with h1|h1
  · exact (min_le_left _ _).trans h1
  exact (min_le_right _ _).trans (max_le (by norm_num) (by linarith only [h1]))

def poleAmount (G : SimpleGraph V) (j : V → ℝ) :=
  if D.large.card ≤ 1 then 0
  else if D.large.card = 2 then D.pairAmount j
  else if D.large.card = 3 then 3/2 * D.e + D.spill G / 2
  else 2*D.e - 1/2

theorem all_counts (hc : G.Preconnected) (j : V → ℝ) (hj : ∀ v ∈ D.rem, 0 ≤ j v) :
    D.loss ≤ D.extraDebit j + D.poleAmount G j := by
  have hd := D.fee_le_extra j hj
  unfold poleAmount
  split
  · rename_i h
    rw [add_zero]
    exact (D.small h).trans hd
  split
  · rename_i h
    obtain ⟨v,w,hvw,hl⟩ := card_eq_two.mp h
    have hv := D.large_sub (show v ∈ D.large by simp [hl])
    have hw := D.large_sub (show w ∈ D.large by simp [hl])
    rw [D.two_extra hvw hl j hj,D.pairAmount_eq j hvw hl]
    linarith only [D.away_poles hvw hv hw]
  split
  · rename_i h
    linarith only [D.three_spill hc h.ge,hd]
  linarith only [D.many (by omega),hd]

end Reservations.Laminar.HeadTripod.Cell
#print axioms Reservations.Laminar.HeadTripod.Cell.all_counts
