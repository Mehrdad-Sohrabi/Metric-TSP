import Reservations.LowCredit

/-!
# Refining a finite layer sum without changing the cell integral

If two lists of price levels have identical cumulative weights at each
edge cost, the same sum is obtained for every function of the high-price
labels that vanishes for the empty high set. Extra thresholds are allowed.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2200000

def above (S : Finset ℝ) (t : ℝ) := S.filter (t ≤ ·)

theorem refine_sum (S A B : Finset ℝ) (v w : ℝ → ℝ) (f : Finset ℝ → ℝ) (h0 : f ∅ = 0)
    (same : ∀ a ∈ S, (∑ t ∈ A, if t ≤ a then v t else 0) =
      ∑ t ∈ B, if t ≤ a then w t else 0) :
    (∑ t ∈ A, v t*f (above S t)) = ∑ t ∈ B, w t*f (above S t) := by
  induction S using Finset.induction_on_min with
  | empty => simp [above,h0]
  | @insert a S ha ih =>
    have hs (t : ℝ) : f (above (insert a S) t) =
        f (above S t) + (if t ≤ a then f (insert a S)-f S else 0) := by
      by_cases le : t ≤ a
      · have sub (i) (hi : i ∈ S) : t ≤ i := le.trans (ha i hi).le
        have sub' : ∀ i ∈ insert a S, t ≤ i := by
          intro i hi
          rcases mem_insert.mp hi with rfl|h
          · exact le
          exact sub i h
        rw [ite_eq_left le,above,above,filter_true_of_mem sub',filter_true_of_mem sub]
        ring
      simp [above,filter_insert,le]
    have rewriteSum (E : Finset ℝ) (g : ℝ → ℝ) :
        (∑ t ∈ E, g t*f (above (insert a S) t)) =
        (∑ t ∈ E, g t*f (above S t)) +
        (∑ t ∈ E, if t ≤ a then g t else 0)*(f (insert a S)-f S) := by
      rw [sum_mul,← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [hs,mul_add]
      split <;> simp
    rw [rewriteSum,rewriteSum,ih (fun b hb => same b (mem_insert_of_mem hb)),
      same a (mem_insert_self _ _)]

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {t : ℝ}

def measured (x : Vec n) (F : Labels n) :=
  ∑ C : (edgeGraph F).ConnectedComponent, capped x (compVerts C)

theorem measured_all (x : Vec n) : measured x (edgeFinset n) = 0 := by
  refine sum_eq_zero fun C _ => ?_
  have eq : compVerts C = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨b,hb⟩ := compVerts_nonempty C
    rw [mem_compVerts]
    refine Eq.trans ?_ (mem_compVerts.mp hb)
    by_cases h : a = b
    · exact h ▸ rfl
    have ha : (edgeGraph (edgeFinset n)).Adj a b :=
      edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp h⟩,h⟩
    exact SimpleGraph.ConnectedComponent.sound ha.reachable
  rw [eq,cap_full]

open Column
theorem window_compress (d : Bands c x) (ht : 0 ≤ t) : windowCost d.u t = d.compress t := by
  unfold windowCost window Bands.compress Bands.adjusted Bands.cumulative accumulated clipped gridStep
  rw [mul_add,mul_max_of_nonneg _ _ ht,mul_sub,mul_one,mul_zero,
    mul_left_comm t (1+(u:ℝ))]
  generalize phase (mu:ℝ) (reduced t) d.u = b
  rcases le_total t ((1+(u:ℝ))*(t*b)) with h|h
  · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr h)]
    norm_num [mu,rho,u]
    ring
  · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    norm_num [mu,rho,u]
    ring

theorem integrate_caps (hc : IsMetric c) (x : Vec n) (d : Bands c x)
    {S : Finset ℝ} {w : ℝ → ℝ}
    (sub : levels c ⊆ S)
    (hs : ∀ s ∈ S, (∑ t ∈ S, if t ≤ s then w t else 0) = d.compress s) :
    (∑ t ∈ S, w t * truncatedAt c x t) = Icap hc x d.u := by
  let f (V : Finset ℝ) := measured x ((edgeFinset n).filter fun e => c e ∉ V)
  have eq (t : ℝ) : f (above (levels c) t) = truncatedAt c x t := by
    have hh : (edgeFinset n).filter (fun e => c e ∉ above (levels c) t) = low c t := by
      apply filter_congr
      intro e he
      simp [above,show c e ∈ levels c from mem_image_of_mem _ he]
    rw [Bands.Schedules.cap_total]
    exact congrArg (measured x) hh
  have h0 : f ∅ = 0 := by simp [f,measured_all]
  unfold Icap width
  simp_rw [← eq]
  refine refine_sum _ _ _ _ _ _ h0 ?_
  intro a ha
  rw [hs _ (sub ha),telescope (levels c) (hasWidth hc).choose_spec.2
    (windowCost d.u) (by simp [windowCost]) _ ha,window_compress d (level_nn hc ha)]

end Reservations.Grid
