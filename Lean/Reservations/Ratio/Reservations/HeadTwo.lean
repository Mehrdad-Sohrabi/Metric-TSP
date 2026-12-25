import Reservations.HeadLocal

/-!
# Two poles in the local second-loss estimate

This establishes the inequalities preceding Lemma `head:ancestor` in §8.
The result isolates the only remaining local improvement needed from the
proposal comparison. If the ordinary loss bound fails, the lesser-share
threshold is exceeded and every split of the poles carries flexible mass
strictly larger than the excess. Thus a failure of rule (iii) in its
enabled range must furnish the witness, even for an arbitrary chosen
split of the poles.
-/

noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset SimpleGraph
open scoped Classical

variable {I V : Type*} (D : Cell I V) {G : SimpleGraph V}

def lesser (v w : V) : ℝ := ∑ i ∈ D.live, min (D.share i v) (D.share i w)
def splitMass (G : SimpleGraph V) (a b : V) : ℝ :=
  ∑ i ∈ D.live, if D.sees G a b i then D.mass i else 0

def topDef (v : V) : ℝ := max 0 (1 - D.b v)
def extraFee (j : V → ℝ) (v : V) : ℝ := min (D.b v) (min (1/2) (D.topDef v + j v))
def extraDebit (j : V → ℝ) : ℝ := ∑ v ∈ D.rem, D.extraFee j v
def target (j : V → ℝ) (v w : V) : ℝ :=
  D.topDef v + D.topDef w + (j v + j w)

def relief (e : ℝ) : ℝ :=
  if 0.28299968382075 < e ∧ e < 0.4 then 0.009 + 0.05 * (e - 0.282) else 0

theorem relief_le {e : ℝ} (he : 0 ≤ e) : relief e ≤ e / 4 := by
  unfold relief
  split_ifs with h
  · linarith [h.1]
  · linarith

def Eligible (j : V → ℝ) (v w : V) : Prop :=
  D.target j v w < 1/2 ∧ D.target j v w + 3/2 * D.e - relief D.e < D.lesser v w

/-- For a split between the two poles the lesser shares use at most half
the corresponding mass, since both shares have to be positive. -/
theorem lesser_le {v w a b : V} (hvw : v ≠ w) (hv : v ∈ D.rem) (hw : w ∈ D.rem)
    (ha : (G.deleteEdges {s(a,b)}).Reachable a v)
    (hb : (G.deleteEdges {s(a,b)}).Reachable b w) :
    2 * D.lesser v w ≤ D.splitMass G a b := by
  have ht : ({v,w} : Finset V) ⊆ D.rem := insert_subset hv (singleton_subset_iff.mpr hw)
  unfold splitMass lesser
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  by_cases hp : 0 < D.share i v ∧ 0 < D.share i w
  · have hs : D.sees G a b i := ⟨⟨v,hv,ha,hp.1⟩,⟨w,hw,hb,hp.2⟩⟩
    rw [ite_eq_left hs]
    have H := (sum_le_sum_of_subset_of_nonneg (f := D.share i) ht
      (fun _ hj _ => D.nonneg i hi _ hj)).trans (D.row i hi)
    rw [sum_pair hvw] at H
    linarith [min_le_left (D.share i v) (D.share i w), min_le_right (D.share i v) (D.share i w)]
  · have h0 : min (D.share i v) (D.share i w) ≤ 0 :=
      le_of_not_gt fun h => hp (lt_min_iff.mp h)
    refine le_trans (show 2 * min (D.share i v) (D.share i w) ≤ 0 by linarith) ?_
    split
    · exact D.mass_nn hi
    · exact le_rfl

theorem lesser_le_excess (hc : G.Preconnected) (h : D.NoSplit G) {v w : V}
    (hvw : v ≠ w) (hv : v ∈ D.rem) (hw : w ∈ D.rem) :
    D.lesser v w ≤ (1+D.e)/2 := by
  obtain ⟨b,hb,hbw⟩ := first_edge (hc v w) hvw
  have h' := (D.lesser_le hvw hv hw (a := v) (b := b) (.refl _) hbw).trans (h v b hb)
  linarith

theorem away_poles {v w : V} (hvw : v ≠ w) (hv : v ∈ D.rem) (hw : w ∈ D.rem) :
    D.loss ≤ D.lesser v w + ∑ u ∈ D.rem \ {v,w}, D.b u := by
  have ht : ({v,w} : Finset V) ⊆ D.rem := insert_subset hv (singleton_subset_iff.mpr hw)
  refine (D.away ht).trans (add_le_add ?_ le_rfl)
  apply sum_le_sum
  intro i hi
  rw [sum_pair hvw]
  exact le_min (by linarith [D.keep i hi w hw]) (by linarith [D.keep i hi v hv])

/-- The off-pole children contribute their full exterior mass to d(D). -/
theorem two_debit {v w : V} (hvw : v ≠ w) (hl : D.large = {v,w}) :
    D.debit = (∑ u ∈ D.rem \ {v,w}, D.b u) + (D.topDef v + D.topDef w) := by
  have hv : v ∈ D.large := by simp [hl]
  have hw : w ∈ D.large := by simp [hl]
  have ht : ({v,w} : Finset V) ⊆ D.rem := hl ▸ D.large_sub
  unfold debit
  rw [← sum_sdiff ht,sum_pair hvw,D.fee_large hv,D.fee_large hw]
  exact congrArg (· + (D.topDef v + D.topDef w)) (sum_congr rfl fun u hu =>
    D.fee_small (mem_sdiff.mp hu).1 (by rw [hl]; exact (mem_sdiff.mp hu).2))

theorem two_extra {v w : V} (hvw : v ≠ w) (hl : D.large = {v,w})
    (j : V → ℝ) (hj : ∀ u ∈ D.rem, 0 ≤ j u) :
    D.extraDebit j = (∑ u ∈ D.rem \ {v,w}, D.b u) +
      (min (1/2) (D.topDef v + j v) + min (1/2) (D.topDef w + j w)) := by
  have he : ∀ u ∈ D.large, D.extraFee j u = min (1/2) (D.topDef u + j u) :=
    fun u hu => min_eq_right ((min_le_left _ _).trans (mem_filter.mp hu).2)
  have ht : ({v,w} : Finset V) ⊆ D.rem := hl ▸ D.large_sub
  have small : ∀ u ∈ D.rem \ {v,w}, D.extraFee j u = D.b u := by
    intro u hu
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hu
    have hu' : D.b u < 1/2 := lt_of_not_ge fun h => h2 (hl ▸ mem_filter.mpr ⟨h1,h⟩)
    have lower : 1 - D.b u ≤ D.topDef u := le_max_right _ _
    exact min_eq_left (le_min hu'.le (by linarith [hj u h1]))
  unfold extraDebit
  rw [← sum_sdiff ht,sum_pair hvw,he v (by simp [hl]),he w (by simp [hl]),sum_congr rfl small]

/-- The increment in d' over d is at least the smaller of J₀ and (1/2 − T₀)₊. -/
theorem increment {v w : V} (hvw : v ≠ w) (hl : D.large = {v,w})
    (j : V → ℝ) (hj : ∀ u ∈ D.rem, 0 ≤ j u) :
    min (j v + j w) (max 0 (1/2 - (D.topDef v + D.topDef w))) ≤ D.extraDebit j - D.debit := by
  rw [D.two_debit hvw hl,D.two_extra hvw hl j hj]
  have hv : v ∈ D.large := by simp [hl]
  have hw : w ∈ D.large := by simp [hl]
  have hv' := (mem_filter.mp hv).2
  have hw' := (mem_filter.mp hw).2
  have jv := hj _ (D.large_sub hv)
  have jw := hj _ (D.large_sub hw)
  unfold topDef
  grind

/-- Off the proposal set, the two-pole loss is paid by d' and the stated
residual. Equivalently, excess loss forces eligibility. -/
theorem eligible_of_gap (hc : G.Preconnected) (h : D.NoSplit G)
    (he : 0 ≤ D.e) {v w : V} (hvw : v ≠ w) (hl : D.large = {v,w})
    (j : V → ℝ) (hj : ∀ u ∈ D.rem, 0 ≤ j u)
    (hg : D.extraDebit j + 3/2 * D.e - relief D.e < D.loss) : D.Eligible j v w := by
  have hv : v ∈ D.rem := D.large_sub (show v ∈ D.large by simp [hl])
  have hw : w ∈ D.rem := D.large_sub (show w ∈ D.large by simp [hl])
  have L := D.away_poles hvw hv hw
  have B := D.lesser_le_excess hc h hvw hv hw
  have R := relief_le he
  rw [D.two_extra hvw hl j hj] at hg
  have hv0 : 0 ≤ D.topDef v + j v := add_nonneg (le_max_left _ _) (hj v hv)
  have hw0 : 0 ≤ D.topDef w + j w := add_nonneg (le_max_left _ _) (hj w hw)
  unfold Eligible target
  rcases le_total (1/2) (D.topDef v + j v) with hv'|hv'
  · rw [min_eq_left hv'] at hg
    have h0 : 0 ≤ min (1/2) (D.topDef w + j w) := le_min (by norm_num) hw0
    exfalso
    linarith
  rw [min_eq_right hv'] at hg
  rcases le_total (1/2) (D.topDef w + j w) with hw'|hw'
  · rw [min_eq_left hw'] at hg
    exfalso
    linarith
  rw [min_eq_right hw'] at hg
  constructor <;> linarith

theorem forced_flex {v w : V} (hvw : v ≠ w) (hl : D.large = {v,w})
    (j : V → ℝ) (hj : ∀ u ∈ D.rem, 0 ≤ j u) (he : 0 ≤ D.e)
    (h : D.Eligible j v w) {a b : V}
    (ha : (G.deleteEdges {s(a,b)}).Reachable a v)
    (hb : (G.deleteEdges {s(a,b)}).Reachable b w) :
    D.e < D.splitMass G a b := by
  have hv : v ∈ D.rem := D.large_sub (show v ∈ D.large by simp [hl])
  have hw : w ∈ D.rem := D.large_sub (show w ∈ D.large by simp [hl])
  have hv0 : 0 ≤ D.topDef v := le_max_left _ _
  have hw0 : 0 ≤ D.topDef w := le_max_left _ _
  have h' := h.2
  unfold target at h'
  linarith [hj v hv,hj w hw,relief_le he,D.lesser_le hvw hv hw ha hb]

end Reservations.Laminar.HeadTripod.Cell
