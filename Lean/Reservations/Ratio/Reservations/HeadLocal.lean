import Reservations.HeadTripod
import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

/-!
# The second loss at one cell

In §8 of *Reservations and parity correction for metric TSP*, a row is a live
direction and a column is a remaining child. The total mass of a direction before
the first drop is `mass`, the portion going to a remaining child is `share`, and
the continuing part is `kept`. Rule (i) fails if the mass of all flexible rows
on each edge split is at most 1 + e. The proof works for an arbitrary finite
set of directions and arbitrary nonnegative real shares.

The three-child argument uses two genuine edge splits, chosen by `two_ends`.
No enumeration of the orders of all the rows is required.
-/

noncomputable section
namespace Reservations.Laminar.HeadTripod
open Finset SimpleGraph
open scoped Classical

/-- Local data after removing portions ending at removed children. If there is
no remaining child the kept share may be zero. The upper bounds still apply
when the algorithm keeps more than a largest remaining share. -/
structure Cell (I V : Type*) where
  live : Finset I
  rem : Finset V
  e : ℝ
  b : V → ℝ
  share : I → V → ℝ
  mass : I → ℝ
  kept : I → ℝ
  nonneg : ∀ i ∈ live, ∀ v ∈ rem, 0 ≤ share i v
  row : ∀ i ∈ live, ∑ v ∈ rem, share i v ≤ mass i
  col : ∀ v ∈ rem, ∑ i ∈ live, share i v ≤ b v
  cut : ∑ v ∈ rem, b v ≤ 2 + e
  keep_nn : ∀ i ∈ live, 0 ≤ kept i
  keep : ∀ i ∈ live, ∀ v ∈ rem, share i v ≤ kept i

namespace Cell
variable {I V : Type*} (D : Cell I V) {G : SimpleGraph V}

/-- Unweighted second loss ℓ at the cell. -/
def loss : ℝ := ∑ i ∈ D.live, ((∑ v ∈ D.rem, D.share i v) - D.kept i)

/-- The contribution of child v to d(D). -/
def fee (v : V) : ℝ := min (D.b v) (max 0 (1 - D.b v))

def debit : ℝ := ∑ v ∈ D.rem, D.fee v

def large : Finset V := D.rem.filter fun v => 1/2 ≤ D.b v

/-- A direction sees a split if two of its remaining positive shares are on
opposite sides. Counting flexible directions that also involve removed
children only increases the left side of the rule (i) test. -/
def sees (G : SimpleGraph V) (a b : V) (i : I) : Prop :=
  (∃ v ∈ D.rem, (G.deleteEdges {s(a,b)}).Reachable a v ∧ 0 < D.share i v) ∧
  (∃ u ∈ D.rem, (G.deleteEdges {s(a,b)}).Reachable b u ∧ 0 < D.share i u)

/-- The bound obtained by failing retention rule (i). -/
def NoSplit (G : SimpleGraph V) : Prop :=
  ∀ a b, G.Adj a b →
    ∑ i ∈ D.live, (if D.sees G a b i then D.mass i else 0) ≤ 1 + D.e

theorem b_nn {v : V} (hv : v ∈ D.rem) : 0 ≤ D.b v :=
  (sum_nonneg fun i hi => D.nonneg i hi v hv).trans (D.col v hv)

theorem mass_nn {i : I} (hi : i ∈ D.live) : 0 ≤ D.mass i :=
  (sum_nonneg fun v hv => D.nonneg i hi v hv).trans (D.row i hi)

theorem fee_nn {v : V} (hv : v ∈ D.rem) : 0 ≤ D.fee v :=
  le_min (D.b_nn hv) (le_max_left _ _)

theorem large_sub : D.large ⊆ D.rem := filter_subset _ _

theorem fee_large {v : V} (hv : v ∈ D.large) : D.fee v = max 0 (1 - D.b v) := by
  have h := (mem_filter.mp hv).2
  exact min_eq_right (max_le (D.b_nn (D.large_sub hv)) (by linarith))

theorem fee_small {v : V} (hv : v ∈ D.rem) (hs : v ∉ D.large) : D.fee v = D.b v := by
  have h : D.b v < 1/2 := lt_of_not_ge fun hi => hs (mem_filter.mpr ⟨hv,hi⟩)
  exact min_eq_left (le_max_of_le_right (by linarith))

theorem fee_subset {A : Finset V} (h : A ⊆ D.rem) :
    ∑ v ∈ A, D.fee v ≤ D.debit :=
  sum_le_sum_of_subset_of_nonneg h (fun _ hv _ => D.fee_nn hv)

theorem away {A : Finset V} (h : A ⊆ D.rem) :
    D.loss ≤ (∑ i ∈ D.live, ((∑ v ∈ A, D.share i v) - D.kept i)) +
      ∑ v ∈ D.rem \ A, D.b v := by
  calc D.loss = (∑ i ∈ D.live, ((∑ v ∈ A, D.share i v) - D.kept i)) +
        ∑ i ∈ D.live, ∑ v ∈ D.rem \ A, D.share i v := by
          unfold loss
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ => by
            rw [← sum_sdiff h (f := D.share i)]
            ring
    _ ≤ _ := by
      rw [sum_comm (s := D.live) (t := D.rem \ A)]
      exact add_le_add le_rfl (sum_le_sum fun v hv => D.col _ (mem_sdiff.mp hv).1)

theorem away_cut {A : Finset V} (h : A ⊆ D.rem) :
    ∑ v ∈ D.rem \ A, D.b v ≤ 2 + D.e - ∑ v ∈ A, D.b v := by
  rw [le_sub_iff_add_le, sum_sdiff h]
  exact D.cut

theorem fixed {v : V} (hv : v ∈ D.rem) : D.loss ≤ ∑ w ∈ D.rem \ {v}, D.b w := by
  refine (D.away (singleton_subset_iff.mpr hv)).trans (add_le_of_nonpos_left ?_)
  exact sum_nonpos fun i hi => by rw [sum_singleton]; exact sub_nonpos.mpr (D.keep i hi v hv)

/-- At most one large child. -/
theorem small (h : D.large.card ≤ 1) : D.loss ≤ D.debit := by
  rcases D.large.eq_empty_or_nonempty with he|⟨v,hv⟩
  · have h0 := D.away (empty_subset D.rem)
    simp only [sum_empty, zero_sub, sdiff_empty] at h0
    refine h0.trans (le_trans (add_le_of_nonpos_left (sum_nonpos fun i hi =>
      neg_nonpos.mpr (D.keep_nn i hi))) ?_)
    exact le_of_eq (sum_congr rfl fun u hu => (D.fee_small hu (by simp [he])).symm)
  · refine (D.fixed (D.large_sub hv)).trans ?_
    refine le_trans ?_ (D.fee_subset (sdiff_subset (s := D.rem) (t := {v})))
    exact sum_le_sum fun u hu => (D.fee_small (mem_sdiff.mp hu).1 (fun h' =>
      (mem_sdiff.mp hu).2 (mem_singleton.mpr (card_le_one.mp h u h' v hv)))).symm.le

theorem debit_large : (D.large.card : ℝ) - (2 + D.e) ≤ D.debit := by
  have sum_b : ∑ v ∈ D.large, D.b v ≤ 2 + D.e :=
    (sum_le_sum_of_subset_of_nonneg D.large_sub fun _ hv _ => D.b_nn hv).trans D.cut
  have h : ∑ v ∈ D.large, (1 - D.b v) ≤ D.debit :=
    (sum_le_sum fun v hv => show 1 - D.b v ≤ D.fee v by rw [D.fee_large hv]; exact le_max_right _ _).trans
      (D.fee_subset D.large_sub)
  rw [sum_sub_distrib] at h
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  linarith

/-- Four or more large children. -/
theorem many (h : 4 ≤ D.large.card) : D.loss ≤ D.debit + 2 * D.e - 1/2 := by
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < D.large.card by omega)
  have h1 := (D.fixed (D.large_sub hv)).trans
    (D.away_cut (singleton_subset_iff.mpr (D.large_sub hv)))
  rw [sum_singleton] at h1
  have h2 : 4 ≤ (D.large.card : ℝ) := by exact_mod_cast h
  linarith [D.debit_large,(mem_filter.mp hv).2]

/-- One isolated large child accounts for at most one split budget. -/
theorem solo (h : D.NoSplit G) {v u w : V}
    (hv : v ∈ D.rem) (hu : u ∈ D.rem) (hw : w ∈ D.rem)
    (hvuw : Isolates G v u w) :
    ∑ i ∈ D.live, (if 0 < D.share i v ∧ (0 < D.share i u ∨ 0 < D.share i w)
      then D.mass i else 0) ≤ 1 + D.e := by
  obtain ⟨a,b,hab,rv,ru,rw⟩ := hvuw
  refine le_trans ?_ (h a b hab)
  refine sum_le_sum fun i hi => ?_
  split_ifs with h₁ h₂ h₂
  · exact le_rfl
  · exact (h₂ ⟨⟨v,hv,rv,h₁.1⟩, h₁.2.elim (fun p => ⟨u,hu,ru,p⟩)
      (fun p => ⟨w,hw,rw,p⟩)⟩).elim
  · exact D.mass_nn hi
  · exact le_rfl

private theorem three_row {a b c r m : ℝ} (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hc : 0 ≤ c)
    (hM : a + b + c ≤ m) (ha' : a ≤ r) (hb' : b ≤ r) (hc' : c ≤ r) :
    a + (b + c) - r ≤
      ((if 0 < a ∧ (0 < b ∨ 0 < c) then m else 0) +
       (if 0 < b ∧ (0 < a ∨ 0 < c) then m else 0)) / 4 + c / 2 := by
  split_ifs <;> grind

/-- **Three large children.** The theorem chooses the two splits in the actual
tree. Using the rule (i) failure, it proves the loss bound. -/
theorem three (hc : G.Preconnected) (h : D.NoSplit G)
    (hk : 3 ≤ D.large.card) : D.loss ≤ D.debit + 3/2 * D.e := by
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
  have first := D.solo h hvr hur hwr sv
  have second := D.solo h hur hvr hwr su
  have combined := sum_le_sum (s := D.live) fun i hi =>
    three_row (D.nonneg i hi v hvr) (D.nonneg i hi u hur) (D.nonneg i hi w hwr)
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

end Cell
end Reservations.Laminar.HeadTripod
