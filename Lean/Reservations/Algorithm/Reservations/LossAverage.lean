import Reservations.LossMajorant
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The average of `C_r + L` over the threshold

The chain of a direction does not depend on the threshold; only where it stops does
(`Family.freeSeq`, `Family.chain_eq_free`). So the mass lost by a direction telescopes into
the losses at the successive cells of its chain (`Family.chain_telescope`), and the loss at a
cell `D` occurs only if `D` is discarded, which at the initial retention needs `η < e(D)`
(`not_initKeep_lt`). Averaging over `η = z/154` with `z` uniform on `[0,1]` each such loss is
weighted by at most `min(1, 154·e(D))`, the paper's `F_η(e)` (`step_integral_le`).

`paperNeedBound_average`: `PaperNeedBound … X` with the explicit
`X = ∑_{cleared links} 2·s·m + ∑_{other directions} s·((m - massIn(side))
      + ∑_k Δ_k·min(1, max(0, 154·e(C_k)))) + ∑_U sigmaPos(U)·restoreBound(e(U))`,
where `C_0 ⊇ C_1 ⊇ …` is the chain of the direction and `Δ_k` the mass lost at `C_k`.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

namespace Family
variable {n : ℕ} (L : Family n) (w : Finset (Fin n) → ℝ)

/-- One step of the chain that never stops: a member with children passes to a child of largest
weight. -/
def freeNext (p : L.Node) : L.Node :=
  if hc : (L.children p).Nonempty then
    (L.firstMax w hc)
  else p

/-- The cells of the chain from `p`, independent of any retention. -/
def freeSeq (p : L.Node) (k : ℕ) : L.Node := (L.freeNext w)^[k] p

variable {L w} {keep : Finset (Fin n) → Prop}

theorem freeSeq_succ (p : L.Node) (k : ℕ) :
    L.freeSeq w p (k+1) = L.freeNext w (L.freeSeq w p k) :=
  Function.iterate_succ_apply' _ _ _

theorem chainNext_eq_free {p : L.Node} (hk : ¬ keep p.val) :
    L.chainNext keep w p = L.freeNext w p := by
  unfold chainNext freeNext
  rw [ite_eq_right hk]

/-- Until it stops, the chain follows the free chain. -/
theorem chainSeq_eq_free (p : L.Node) (k : ℕ) (hk : ∀ i < k, ¬ keep (L.freeSeq w p i).val) :
    L.chainSeq keep w p k = L.freeSeq w p k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [chainSeq_succ,ih fun i hi => hk i (by omega),freeSeq_succ,
      chainNext_eq_free (hk k (by omega))]

theorem freeNext_child {p : L.Node} (hc : (L.children p).Nonempty) : L.freeNext w p ∈ L.children p := by
  have e : L.freeNext w p = (L.firstMax w hc) := by
    unfold freeNext
    rw [dite_eq_left hc]
  rw [e]
  exact (L.firstMax_spec w hc).1

theorem freeNext_le (p : L.Node) : L.freeNext w p ≤ p := by
  by_cases hc : (L.children p).Nonempty
  · exact ((L.mem_children.mp (freeNext_child hc)).1).le
  · unfold freeNext
    rw [dite_eq_right hc]

theorem freeSeq_le (p : L.Node) (k : ℕ) : L.freeSeq w p k ≤ p := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [freeSeq_succ]
    exact (freeNext_le _).trans ih

theorem freeSeq_anti (p : L.Node) (k : ℕ) : L.freeSeq w p (k+1) ≤ L.freeSeq w p k := by
  rw [freeSeq_succ]
  exact freeNext_le _

/-- The free chain reaches a singleton within `|p|` steps. -/
theorem freeSeq_sing_or (p : L.Node) (k : ℕ) :
    (∃ v, (L.freeSeq w p k).val = {v}) ∨ (L.freeSeq w p k).val.card + k ≤ p.val.card := by
  induction k with
  | zero => exact .inr (by simp [freeSeq])
  | succ k ih =>
    rcases ih with ⟨v,hv⟩|h
    · left
      refine ⟨v,?_⟩
      have hle := L.le_iff.mp (freeSeq_anti (w := w) p k)
      rw [hv] at hle
      obtain ⟨u,hu⟩ := L.ne _ (L.freeSeq w p (k+1)).2
      have hu' := hle hu
      rw [mem_singleton] at hu'
      subst hu'
      exact Subset.antisymm hle (singleton_subset_iff.mpr hu)
    · by_cases hs : ∃ v, (L.freeSeq w p k).val = {v}
      · obtain ⟨v,hv⟩ := hs
        left
        refine ⟨v,?_⟩
        have hle := L.le_iff.mp (freeSeq_anti (w := w) p k)
        rw [hv] at hle
        obtain ⟨u,hu⟩ := L.ne _ (L.freeSeq w p (k+1)).2
        have hu' := hle hu
        rw [mem_singleton] at hu'
        subst hu'
        exact Subset.antisymm hle (singleton_subset_iff.mpr hu)
      · right
        push Not at hs
        obtain ⟨v,hv⟩ := L.ne _ (L.freeSeq w p k).2
        obtain ⟨q,hq,_⟩ := L.point_child hv (hs v)
        have hlt := (L.mem_children.mp (freeNext_child (w := w) ⟨q,hq⟩)).1
        rw [freeSeq_succ]
        have := card_lt_card (L.lt_iff.mp hlt)
        omega

theorem exists_keep_free (hsingle : ∀ v, keep {v}) (p : L.Node) :
    ∃ k, keep (L.freeSeq w p k).val := by
  rcases freeSeq_sing_or (w := w) p p.val.card with ⟨v,hv⟩|h
  · exact ⟨p.val.card,by rw [hv]; exact hsingle v⟩
  · exfalso
    have := card_pos.mpr (L.ne _ (L.freeSeq w p p.val.card).2)
    omega

/-- The index where the chain stops: the first kept cell of the free chain. -/
def stopIdx (hsingle : ∀ v, keep {v}) (p : L.Node) : ℕ :=
  Nat.find (exists_keep_free (w := w) hsingle p)

theorem stopIdx_le (hsingle : ∀ v, keep {v}) (p : L.Node) :
    stopIdx (w := w) hsingle p ≤ p.val.card := by
  refine Nat.find_min' _ ?_
  rcases freeSeq_sing_or (w := w) p p.val.card with ⟨v,hv⟩|h
  · rw [hv]
    exact hsingle v
  · exfalso
    have := card_pos.mpr (L.ne _ (L.freeSeq w p p.val.card).2)
    omega

/-- **The chain ends at the first kept cell of the free chain.** -/
theorem chain_eq_free (hsingle : ∀ v, keep {v}) (p : L.Node) :
    L.chain keep w p = L.freeSeq w p (stopIdx (w := w) hsingle p) := by
  have hmin : ∀ i < stopIdx (w := w) hsingle p, ¬ keep (L.freeSeq w p i).val :=
    fun i hi => Nat.find_min (exists_keep_free (w := w) hsingle p) hi
  have heq := chainSeq_eq_free (keep := keep) (w := w) p _ hmin
  have hk : keep (L.chainSeq keep w p (stopIdx (w := w) hsingle p)).val := by
    rw [heq]
    exact Nat.find_spec (exists_keep_free (w := w) hsingle p)
  rw [chain_eq_of_keep hsingle hk,heq]

/-- **Telescoping the loss along the chain.** For any `g` on cells, `g(start) - g(end)` is the sum
over the free chain of the steps actually taken, those whose cells are all discarded. -/
theorem chain_telescope (hsingle : ∀ v, keep {v}) (p : L.Node) (g : Finset (Fin n) → ℝ) :
    g p.val - g (L.chain keep w p).val =
      ∑ k ∈ range p.val.card, if (∀ i ≤ k, ¬ keep (L.freeSeq w p i).val) then
        g (L.freeSeq w p k).val - g (L.freeSeq w p (k+1)).val else 0 := by
  set K := stopIdx (w := w) hsingle p with hK
  have hKle : K ≤ p.val.card := stopIdx_le hsingle p
  have hcond : ∀ k, (∀ i ≤ k, ¬ keep (L.freeSeq w p i).val) ↔ k < K := by
    intro k
    constructor
    · intro h
      by_contra hk
      push Not at hk
      exact h K hk (Nat.find_spec (exists_keep_free (w := w) hsingle p))
    · intro hk i hi
      exact Nat.find_min (exists_keep_free (w := w) hsingle p) (lt_of_le_of_lt hi hk)
  rw [chain_eq_free hsingle p,← hK]
  have htel : (∑ k ∈ range K, (g (L.freeSeq w p k).val - g (L.freeSeq w p (k+1)).val)) =
      g p.val - g (L.freeSeq w p K).val :=
    Finset.sum_range_sub' (fun k => g (L.freeSeq w p k).val) K
  rw [← htel]
  symm
  calc (∑ k ∈ range p.val.card, if (∀ i ≤ k, ¬ keep (L.freeSeq w p i).val) then
        g (L.freeSeq w p k).val - g (L.freeSeq w p (k+1)).val else 0)
      = ∑ k ∈ range p.val.card, if k < K then
        g (L.freeSeq w p k).val - g (L.freeSeq w p (k+1)).val else 0 :=
        sum_congr rfl fun k _ => by rw [if_congr (hcond k) rfl rfl]
    _ = ∑ k ∈ range K, if k < K then
        g (L.freeSeq w p k).val - g (L.freeSeq w p (k+1)).val else 0 := by
        symm
        refine sum_subset (range_subset_range.mpr hKle) fun k _ hk => ?_
        rw [mem_range] at hk
        rw [ite_eq_right hk]
    _ = ∑ k ∈ range K, (g (L.freeSeq w p k).val - g (L.freeSeq w p (k+1)).val) :=
        sum_congr rfl fun k hk => ite_eq_left (mem_range.mp hk)

end Family

/-- The average over `[0,1]` of the indicator of `z < a` is at most `min 1 (max 0 a)`. -/
theorem step_integral_le (a : ℝ) :
    (∫ z in (0:ℝ)..1, (if z < a then (1:ℝ) else 0)) ≤ min 1 (max 0 a) := by
  have anti : Antitone fun z : ℝ => (if z < a then (1:ℝ) else 0) := by
    intro u v huv
    dsimp only
    by_cases hv : v < a
    · rw [ite_eq_left hv,ite_eq_left (lt_of_le_of_lt huv hv)]
    · rw [ite_eq_right hv]
      split_ifs <;> norm_num
  have hint : ∀ s t : ℝ, IntervalIntegrable (fun z : ℝ => (if z < a then (1:ℝ) else 0))
      MeasureTheory.volume s t := fun s t => anti.intervalIntegrable
  have le1 : (∫ z in (0:ℝ)..1, (if z < a then (1:ℝ) else 0)) ≤ 1 := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one (hint 0 1)
      intervalIntegrable_const (fun z _ => (show (if z < a then (1:ℝ) else 0) ≤ 1 by
        split_ifs <;> norm_num))
    rw [intervalIntegral.integral_const,sub_zero,one_smul] at h
    exact h
  have zero_after : ∀ s, a ≤ s → s ≤ 1 →
      (∫ z in s..1, (if z < a then (1:ℝ) else 0)) = 0 := by
    intro s hs _
    refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun z hz => ?_)
    rw [Set.uIoc_of_le (by linarith)] at hz
    exact ite_eq_right (not_lt.mpr (hs.trans hz.1.le))
  rcases le_or_gt a 0 with ha|ha
  · rw [max_eq_left ha,min_eq_right zero_le_one]
    exact (zero_after 0 ha zero_le_one).le
  · rcases le_or_gt 1 a with ha1|ha1
    · exact le_min le1 (le1.trans (le_max_of_le_right ha1))
    · rw [max_eq_right ha.le,min_eq_right ha1.le]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a 1),
        zero_after a le_rfl ha1.le,add_zero]
      have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ha.le (hint 0 a)
        intervalIntegrable_const (fun z _ => (show (if z < a then (1:ℝ) else 0) ≤ 1 by
          split_ifs <;> norm_num))
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at h
      exact h

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}

/-- A discarded root-free cell at the initial retention has excess above the threshold. -/
theorem not_initKeep_lt {root : Fin n} {z : ℝ} {D : Finset (Fin n)}
    (h : ¬ initKeep x root (Retention.eta z) D) (hr : root ∉ D) :
    z < 154 * (cutSum (splitPoint x root) (Family.lift D) - 2) := by
  have h3 : ¬ (root ∉ D ∧ cutSum (splitPoint x root) (Family.lift D) ≤ 2 + Retention.eta z) :=
    fun h' => h (.inr (.inr h'))
  have hlt : 2 + Retention.eta z < cutSum (splitPoint x root) (Family.lift D) := by
    by_contra hle
    exact h3 ⟨hr,not_lt.mp hle⟩
  rw [Retention.threshold] at hlt
  linarith

section Average
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The cells of the chain of direction `(j,b)`. -/
abbrev cellOf (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (j : Fin (Fintype.card C.Edge)) (b : Bool) (k : ℕ) : (ofBands d hn).Node :=
  (ofBands d hn).freeSeq (W j b) (sideNode hn (adjOf C j) b) k

/-- The mass of direction `(j,b)` lost at the `k`-th cell of its chain. -/
def stepLoss (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
    (j : Fin (Fintype.card C.Edge)) (b : Bool) (k : ℕ) : ℝ :=
  massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b (cellOf hn C W j b k).val -
    massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b (cellOf hn C W j b (k+1)).val

theorem stepLoss_nonneg (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) (j : Fin (Fintype.card C.Edge)) (b : Bool) (k : ℕ) :
    0 ≤ stepLoss hn C L hc hK (T := T) W root j b k := by
  unfold stepLoss
  have := massIn_mono (adjOf C j) (clearedPor_nn C L hc hK (T := T) root j) root b
    (Family.freeSeq_anti (w := W j b) (sideNode hn (adjOf C j) b) k)
  linarith

/-- Whether paid link `j` is cleared at the root. -/
def Cleared (root : Fin n) (j : Fin (Fintype.card C.Edge)) : Prop :=
  root ∈ (adjOf C j).U ∨ root ∈ (adjOf C j).V

/-- The threshold-scaled excess `154·e(C_k)` of the `k`-th cell of the chain of `(j,b)`. -/
def aOf (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
    (j : Fin (Fintype.card C.Edge)) (b : Bool) (k : ℕ) : ℝ :=
  154 * (cutSum (splitPoint x root) (Family.lift (cellOf hn C W j b k).val) - 2)

/-- The pointwise majorant of one direction: a cleared link loses its mass; otherwise the deficit
at the side plus each step of the chain whose cell has excess above the threshold. -/
def dirMajorant (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
    (j : Fin (Fintype.card C.Edge)) (b : Bool) (z : ℝ) : ℝ :=
  if Cleared C root j then
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      ((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j)
  else
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      ((((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j) -
        massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b (sideOf (adjOf C j) b)) +
      ∑ k ∈ range (sideOf (adjOf C j) b).card,
        stepLoss hn C L hc hK (T := T) W root j b k *
          (if z < aOf hn C W root j b k then 1 else 0))

/-- The average bound of one direction: each step loss weighted by `min(1, max(0, 154·e(C_k)))`. -/
def dirBound (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
    (j : Fin (Fintype.card C.Edge)) (b : Bool) : ℝ :=
  if Cleared C root j then
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      ((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j)
  else
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      ((((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j) -
        massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b (sideOf (adjOf C j) b)) +
      ∑ k ∈ range (sideOf (adjOf C j) b).card,
        stepLoss hn C L hc hK (T := T) W root j b k * min 1 (max 0 (aOf hn C W root j b k)))

/-- The pointwise majorant: the sum over all paid directions. -/
def avgMajorant (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
    (z : ℝ) : ℝ :=
  ∑ j : Fin (Fintype.card C.Edge), ∑ b : Bool, dirMajorant hn C L hc hK (T := T) W root j b z

/-- **The explicit average of `C_r + L`.** -/
def avgBound (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n) : ℝ :=
  ∑ j : Fin (Fintype.card C.Edge), ∑ b : Bool, dirBound hn C L hc hK (T := T) W root j b

/-- **The loss majorant is dominated pointwise.** -/
theorem chainLoss_le_avgMajorant (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) (z : ℝ) :
    chainLoss hn C L hc hK (T := T) (initKeep x root (Retention.eta z)) W root ≤
      avgMajorant hn C L hc hK (T := T) W root z := by
  unfold chainLoss avgMajorant
  refine sum_le_sum fun j _ => sum_le_sum fun b _ => ?_
  unfold dirMajorant
  have hs := ((C.fullPrescription T).links L hc hK).pos (Fin.castAdd (zeroEdges c T).card j)
  by_cases hcl : Cleared C root j
  · rw [ite_eq_left hcl]
    have h0 : massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b
        (starW hn (keep := initKeep x root (Retention.eta z)) (adjOf C j) (W j b) b).val = 0 := by
      unfold massIn clearedPor clearAt
      simp [show root ∈ (adjOf C j).U ∨ root ∈ (adjOf C j).V from hcl]
    rw [h0,sub_zero]
  · rw [ite_eq_right hcl]
    refine mul_le_mul_of_nonneg_left ?_ hs
    have htel := Family.chain_telescope (keep := initKeep x root (Retention.eta z)) (w := W j b)
      (initKeep_single x root _) (sideNode hn (adjOf C j) b)
      (fun E => massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b E)
    have hstar : (starW hn (keep := initKeep x root (Retention.eta z)) (adjOf C j) (W j b) b) =
        (ofBands d hn).chain (initKeep x root (Retention.eta z)) (W j b) (sideNode hn (adjOf C j) b) :=
      rfl
    rw [hstar]
    have hcard : (sideNode hn (adjOf C j) b).val.card = (sideOf (adjOf C j) b).card := rfl
    rw [hcard] at htel
    have hside : (sideNode hn (adjOf C j) b).val = sideOf (adjOf C j) b := rfl
    rw [hside] at htel
    have hroot : root ∉ sideOf (adjOf C j) b := by
      intro h
      apply hcl
      cases b
      · exact .inl h
      · exact .inr h
    have hstep : ∀ k ∈ range (sideOf (adjOf C j) b).card,
        (if (∀ i ≤ k, ¬ initKeep x root (Retention.eta z) ((ofBands d hn).freeSeq (W j b)
          (sideNode hn (adjOf C j) b) i).val) then
          massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b
            ((ofBands d hn).freeSeq (W j b) (sideNode hn (adjOf C j) b) k).val -
          massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b
            ((ofBands d hn).freeSeq (W j b) (sideNode hn (adjOf C j) b) (k+1)).val else 0) ≤
        stepLoss hn C L hc hK (T := T) W root j b k *
          (if z < aOf hn C W root j b k then 1 else 0) := by
      intro k _
      by_cases hev : ∀ i ≤ k, ¬ initKeep x root (Retention.eta z) ((ofBands d hn).freeSeq (W j b)
          (sideNode hn (adjOf C j) b) i).val
      · rw [ite_eq_left hev]
        have hsub : ((ofBands d hn).freeSeq (W j b) (sideNode hn (adjOf C j) b) k).val ⊆
            sideOf (adjOf C j) b :=
          Family.freeSeq_le (w := W j b) (sideNode hn (adjOf C j) b) k
        have hlt : z < aOf hn C W root j b k := not_initKeep_lt (hev k le_rfl) (fun h => hroot (hsub h))
        rw [ite_eq_left hlt,mul_one]
        rfl
      · rw [ite_eq_right hev]
        exact mul_nonneg (stepLoss_nonneg hn C L hc hK (T := T) W root j b k)
          (by split_ifs <;> norm_num)
    have := sum_le_sum hstep
    linarith

theorem stepFn_integrable (a : ℝ) :
    IntervalIntegrable (fun z : ℝ => (if z < a then (1:ℝ) else 0)) MeasureTheory.volume 0 1 := by
  refine Antitone.intervalIntegrable fun u v huv => ?_
  by_cases hv : v < a
  · rw [ite_eq_left hv,ite_eq_left (lt_of_le_of_lt huv hv)]
  · rw [ite_eq_right hv]
    split_ifs <;> norm_num

theorem dirMajorant_integrable (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) (j : Fin (Fintype.card C.Edge)) (b : Bool) :
    IntervalIntegrable (dirMajorant hn C L hc hK (T := T) W root j b) MeasureTheory.volume 0 1 := by
  unfold dirMajorant
  by_cases hcl : Cleared C root j
  · simp only [hcl,ite_true]
    exact intervalIntegrable_const
  · simp only [hcl,ite_false]
    refine (intervalIntegrable_const.add ?_).const_mul _
    have := IntervalIntegrable.sum (range (sideOf (adjOf C j) b).card) fun k _ =>
      (stepFn_integrable (aOf hn C W root j b k)).const_mul (stepLoss hn C L hc hK (T := T) W root j b k)
    convert this using 1
    funext z
    simp [Finset.sum_apply]

theorem dirMajorant_integral_le (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) (j : Fin (Fintype.card C.Edge)) (b : Bool) :
    (∫ z in (0:ℝ)..1, dirMajorant hn C L hc hK (T := T) W root j b z) ≤
      dirBound hn C L hc hK (T := T) W root j b := by
  unfold dirMajorant dirBound
  by_cases hcl : Cleared C root j
  · simp only [hcl,ite_true]
    rw [intervalIntegral.integral_const,sub_zero,one_smul]
  · simp only [hcl,ite_false]
    have hs := ((C.fullPrescription T).links L hc hK).pos (Fin.castAdd (zeroEdges c T).card j)
    have hsum : IntervalIntegrable (fun z => ∑ k ∈ range (sideOf (adjOf C j) b).card,
        stepLoss hn C L hc hK (T := T) W root j b k * (if z < aOf hn C W root j b k then (1:ℝ) else 0))
        MeasureTheory.volume 0 1 := by
      have := IntervalIntegrable.sum (range (sideOf (adjOf C j) b).card) fun k _ =>
        (stepFn_integrable (aOf hn C W root j b k)).const_mul
          (stepLoss hn C L hc hK (T := T) W root j b k)
      convert this using 1
      funext z
      simp [Finset.sum_apply]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const hsum,
      intervalIntegral.integral_const,sub_zero,one_smul,
      intervalIntegral.integral_finsetSum fun k _ =>
        (stepFn_integrable (aOf hn C W root j b k)).const_mul
          (stepLoss hn C L hc hK (T := T) W root j b k)]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_le_sum fun k _ => ?_)) hs
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (step_integral_le _) (stepLoss_nonneg hn C L hc hK (T := T) W root j b k)

theorem avgMajorant_integrable (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) :
    IntervalIntegrable (avgMajorant hn C L hc hK (T := T) W root) MeasureTheory.volume 0 1 := by
  have h2 : ∀ j : Fin (Fintype.card C.Edge), IntervalIntegrable
      (fun z => ∑ b : Bool, dirMajorant hn C L hc hK (T := T) W root j b z) MeasureTheory.volume 0 1 := by
    intro j
    have := IntervalIntegrable.sum (univ : Finset Bool) fun b _ =>
      dirMajorant_integrable hn C L hc hK (T := T) W root j b
    convert this using 1
    funext z
    simp [Finset.sum_apply]
  have := IntervalIntegrable.sum (univ : Finset (Fin (Fintype.card C.Edge))) fun j _ => h2 j
  unfold avgMajorant
  convert this using 1
  funext z
  simp [Finset.sum_apply]

/-- **The average of the majorant is at most the explicit bound.** -/
theorem avgMajorant_integral_le (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) :
    (∫ z in (0:ℝ)..1, avgMajorant hn C L hc hK (T := T) W root z) ≤
      avgBound hn C L hc hK (T := T) W root := by
  unfold avgMajorant avgBound
  have h2 : ∀ j : Fin (Fintype.card C.Edge), IntervalIntegrable
      (fun z => ∑ b : Bool, dirMajorant hn C L hc hK (T := T) W root j b z) MeasureTheory.volume 0 1 := by
    intro j
    have := IntervalIntegrable.sum (univ : Finset Bool) fun b _ =>
      dirMajorant_integrable hn C L hc hK (T := T) W root j b
    convert this using 1
    funext z
    simp [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum fun j _ => h2 j]
  refine sum_le_sum fun j _ => ?_
  rw [intervalIntegral.integral_finsetSum fun b _ => dirMajorant_integrable hn C L hc hK (T := T) W root j b]
  exact sum_le_sum fun b _ => dirMajorant_integral_le hn C L hc hK (T := T) W root j b

theorem paperNeedBound_mono {hn2 : 2 ≤ n} {hT : IsKruskal (-c) T} {root : Fin n} {X X' : ℝ}
    (h : PaperNeedBound hn C L hc hK hn2 hT root X) (hle : X ≤ X') :
    PaperNeedBound hn C L hc hK hn2 hT root X' := by
  obtain ⟨g,hg,hdom,hint⟩ := h
  exact ⟨g,hg,hdom,hint.trans hle⟩

/-- **`PaperNeedBound` with the explicit average of `C_r + L`.** For any chain weights `W`,
in particular the paper's `paperW`. -/
theorem paperNeedBound_average (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    PaperNeedBound hn C L hc hK hn2 hT root (avgBound hn C L hc hK (T := T) W root +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U *
          restoreBound (cutSum (splitPoint x root) U - 2)) := by
  have h := paperNeedBound_explicit hn C L hc hK hn2 hT root (avgMajorant hn C L hc hK (T := T) W root)
    (avgMajorant_integrable hn C L hc hK (T := T) W root)
    fun z _ => (paperPool_loss_le_chainLoss hn C L hc hK hT root W).trans
      (chainLoss_le_avgMajorant hn C L hc hK (T := T) W root z)
  exact paperNeedBound_mono hn C L hc hK h
    (add_le_add (avgMajorant_integral_le hn C L hc hK (T := T) W root) le_rfl)

/-- The same with the site pools, not using the supplementary credit. -/
theorem siteNeedBound_average (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    SiteNeedBound hn C L hc hK hn2 hT root (avgBound hn C L hc hK (T := T) W root +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (sitePortion (T := T) C) U *
          restoreBound (cutSum (splitPoint x root) U - 2)) := by
  have h := siteNeedBound_explicit hn C L hc hK hn2 hT root (avgMajorant hn C L hc hK (T := T) W root)
    (avgMajorant_integrable hn C L hc hK (T := T) W root)
    fun z _ => (sub_le_self _ (siteCredit_nonneg hn C L hc hK hT root)).trans
      ((paperPool_loss_le_chainLoss hn C L hc hK hT root W).trans
        (chainLoss_le_avgMajorant hn C L hc hK (T := T) W root z))
  obtain ⟨g,hg,hdom,hint⟩ := h
  exact ⟨g,hg,hdom,hint.trans (add_le_add (avgMajorant_integral_le hn C L hc hK (T := T) W root) le_rfl)⟩

/-- **An uncleared direction carries its whole common mass across.** The common portions of
a paid link sit on labels between its two children, so at an uncleared link the mass of either
whole side is the link's common mass `m`. -/
theorem massIn_side_eq (root : Fin n) (j : Fin (Fintype.card C.Edge)) (b : Bool)
    (hcl : ¬ Cleared C root j) :
    massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b (sideOf (adjOf C j) b) =
      ((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j) := by
  have hcl' : ¬ (root ∈ (adjOf C j).U ∨ root ∈ (adjOf C j).V) := hcl
  have hU : root ∉ (adjOf C j).U := fun h => hcl' (.inl h)
  have hV : root ∉ (adjOf C j).V := fun h => hcl' (.inr h)
  have hpor : clearedPor (T := T) C L hc hK root j =
      portionAt (T := T) C L hc hK (Fin.castAdd _ j) := by
    funext e
    unfold clearedPor clearAt
    rw [ite_eq_right hcl']
  rw [hpor]
  unfold massIn
  show _ = ∑ e, portionAt (T := T) C L hc hK (Fin.castAdd _ j) e
  refine sum_congr rfl fun e _ => ?_
  split_ifs with h
  · rfl
  · have hnn : 0 ≤ portionAt (T := T) C L hc hK (Fin.castAdd _ j) e :=
      ((C.fullPrescription T).links L hc hK).nn _ e
    rcases hnn.lt_or_eq with hpos | h0
    · exfalso
      have hlab := (portionAt_low C L hc hK (Fin.castAdd _ j) e hpos).1
      unfold fullLabels at hlab
      rw [Fin.addCases_left] at hlab
      obtain ⟨u,hu,v,hv,huv⟩ := (mem_filter.mp hlab).2
      apply h
      cases b
      · exact ⟨u,hu,v,hv,fun h' => hU (h' ▸ hu),fun h' => hV (h' ▸ hv),huv.symm⟩
      · exact ⟨v,hv,u,hu,fun h' => hV (h' ▸ hv),fun h' => hU (h' ▸ hu),Sym2.eq_swap.trans huv.symm⟩
    · exact h0

/-- **The cleared part `C_r`**: both directions of every paid link with the root in one of its
children, at their original prices. -/
def clearedTotal (root : Fin n) : ℝ :=
  ∑ j : Fin (Fintype.card C.Edge), if Cleared C root j then
    2 * (((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      ((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j)) else 0

/-- **The discarding part `L`, averaged over the threshold**: each step loss of an uncleared
direction, at its original price, weighted by `min(1, max(0, 154·e))`, the probability over
`z ∈ [0,1]` that the cell where it is lost is discarded. -/
def discardAverage (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n) :
    ℝ :=
  ∑ j : Fin (Fintype.card C.Edge), if Cleared C root j then 0 else
    ∑ b : Bool, ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      ∑ k ∈ range (sideOf (adjOf C j) b).card,
        stepLoss hn C L hc hK (T := T) W root j b k * min 1 (max 0 (aOf hn C W root j b k))

/-- **The average bound is exactly `C_r + L`.** -/
theorem avgBound_eq (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n) :
    avgBound hn C L hc hK (T := T) W root =
      clearedTotal C L hc hK (T := T) root + discardAverage hn C L hc hK (T := T) W root := by
  unfold avgBound clearedTotal discardAverage
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hcl : Cleared C root j
  · rw [ite_eq_left hcl,ite_eq_left hcl,add_zero,Fintype.sum_bool]
    unfold dirBound
    rw [ite_eq_left hcl,ite_eq_left hcl]
    ring
  · rw [ite_eq_right hcl,ite_eq_right hcl,zero_add]
    refine sum_congr rfl fun b _ => ?_
    unfold dirBound
    rw [ite_eq_right hcl,massIn_side_eq C L hc hK root j b hcl,sub_self,zero_add]

/-- The crude form of the clearing bound: each cleared link costs at most twice its price. -/
theorem clearedTotal_le (root : Fin n) :
    clearedTotal C L hc hK (T := T) root ≤
      ∑ j : Fin (Fintype.card C.Edge), if Cleared C root j then
        2 * ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) else 0 := by
  unfold clearedTotal
  refine sum_le_sum fun j _ => ?_
  split_ifs
  · have hs := ((C.fullPrescription T).links L hc hK).pos (Fin.castAdd _ j)
    have hm : ((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j) ≤ 1 :=
      ((C.fullPrescription T).links L hc hK).ledger.each (Fin.castAdd _ j)
    nlinarith
  · exact le_rfl

/-- **`PaperNeedBound` with `C_r + L` in the paper's form**, for any chain weights `W`
(in particular the paper's first-drop weights `paperW`). -/
theorem paperNeedBound_clearDiscard (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    PaperNeedBound hn C L hc hK hn2 hT root (clearedTotal C L hc hK (T := T) root +
      discardAverage hn C L hc hK (T := T) W root +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U *
          restoreBound (cutSum (splitPoint x root) U - 2)) := by
  rw [← avgBound_eq]
  exact paperNeedBound_average hn C L hc hK hn2 hT root W

/-- The same with the site pools. -/
theorem siteNeedBound_clearDiscard (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    SiteNeedBound hn C L hc hK hn2 hT root (clearedTotal C L hc hK (T := T) root +
      discardAverage hn C L hc hK (T := T) W root +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (sitePortion (T := T) C) U *
          restoreBound (cutSum (splitPoint x root) U - 2)) := by
  rw [← avgBound_eq]
  exact siteNeedBound_average hn C L hc hK hn2 hT root W

end Average

end Reservations.Laminar
