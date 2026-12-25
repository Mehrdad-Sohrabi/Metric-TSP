import Reservations.MetricGrid

/-!
# Reconstructing the edge prices from the threshold steps
The finite differences in the common shift telescope for arbitrary transforms.
Consequently D is exactly the LP clipping premium, and H is the LP minus tree
objective for the sum of all geometric prices below each edge cost.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap RecursiveTSP.Price Column Finset Classical
set_option maxHeartbeats 1000000

def jump (w F : ℝ → ℝ) (s : ℝ) : ℝ := F s - F (s-w s)

theorem telescope (S : Finset ℝ) {w : ℝ → ℝ}
    (hs : ∀ t ∈ S, (∑ s ∈ S, if s ≤ t then w s else 0) = t)
    (F : ℝ → ℝ) (h0 : F 0 = 0) :
    ∀ t ∈ S, (∑ s ∈ S, if s ≤ t then jump w F s else 0) = F t := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S lt ih =>
    have ha : a ∉ S := fun h => (lt a h).false
    have cut (f : ℝ → ℝ) (t : ℝ) (h : ∀ s ∈ S, s ≤ t) :
        (∑ s ∈ S, if s ≤ t then f s else 0) = ∑ s ∈ S, f s :=
      sum_congr rfl fun s hs => ite_eq_left (h s hs)
    have small (t : ℝ) (ht : t ∈ S) :
        (∑ s ∈ S, if s ≤ t then w s else 0) = t := by
      have h := hs t (mem_insert_of_mem ht)
      rw [sum_insert ha, ite_eq_right (lt t ht).not_ge, zero_add] at h
      exact h
    have prev : a-w a = ∑ s ∈ S, w s := by
      have h := hs a (mem_insert_self _ _)
      rw [sum_insert ha, ite_eq_left le_rfl, cut w a (fun s h => (lt s h).le)] at h
      linarith
    intro t ht
    rw [sum_insert ha]
    rcases mem_insert.mp ht with rfl|ht
    · rw [ite_eq_left le_rfl,cut _ t (fun s h => (lt s h).le),jump,prev]
      suffices h : ∑ i ∈ S, jump w F i = F (∑ i ∈ S, w i) by rw [h,sub_add_cancel]
      by_cases ne : S.Nonempty
      · have hlt (s : ℝ) (h : s ∈ S) : s ≤ S.max' ne := le_max' _ _ h
        have h₁ := small _ (max'_mem S ne)
        have h₂ := ih small _ (max'_mem S ne)
        rw [cut _ _ hlt] at h₁ h₂
        rw [h₁,h₂]
      · simp [not_nonempty_iff_eq_empty.mp ne,h0]
    · rw [ite_eq_right (lt t ht).not_ge,zero_add]
      exact ih small t ht

variable {n : ℕ} {c x : Vec n}

theorem transformed_layer {E : Finset (Label n)} (hc : IsMetric c)
    (he : E ⊆ edgeFinset n) (F : ℝ → ℝ) (h0 : F 0 = 0) (y : Vec n) :
    (∑ t ∈ levels c, jump (width hc) F t * ∑ e ∈ E.filter (fun e => t ≤ c e), y e)
      = ∑ e ∈ E, F (c e)*y e := by
  have tel := telescope (levels c) (hasWidth hc).choose_spec.2 F h0
  simp only [sum_filter,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e he' => ?_
  have eq := tel (c e) (mem_image_of_mem c (he he'))
  rw [← eq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp [width]

theorem charge_transform (hc : IsMetric c) (f g : ℝ → ℝ) :
    (∑ i, charge hc f i * g (endpoints hc i)) =
    ∑ t ∈ levels c, jump (width hc) (fun z => z * g z) t * f t := by
  rw [Fintype.sum_sum_type, ← sum_add_distrib]
  conv_rhs => rw [← sum_attach]
  simp only [charge, endpoints, Sum.elim_inl, Sum.elim_inr, attach_eq_univ, jump]
  apply sum_congr rfl
  intro i _
  ring

def accumulated (s b : ℝ) := b*gridStep (mu:ℝ) (reduced b) s
def clipped (s b : ℝ) := max b ((1+(u:ℝ)) * (b * phase (mu:ℝ) (reduced b) s))

theorem defect_price (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) {T : Finset (Label n)} (ht : IsKruskal (-c) T) (s : ℝ) :
    (metricData hn hc hx unit ht).H s =
    lpCost (fun e => accumulated s (c e)) x - ∑ e ∈ T, accumulated s (c e) := by
  let f := fun b => gridStep (mu:ℝ) (reduced b) s
  have h0 : accumulated s 0 = 0 := by simp [accumulated]
  have e₁ := transformed_layer hc (show edgeFinset n ⊆ edgeFinset n from Subset.rfl) _ h0 x
  have e₂ := transformed_layer hc (subset_edgeFinset_of_isSpanningTree ht.1) _
    h0 (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at e₂
  change (∑ i, charge hc (defect c x) i * f (endpoints hc i)) = _
  rw [charge_transform]
  change (∑ t ∈ levels c, jump (width hc) (accumulated s) t * defect c x t) = _
  simp only [defect, ← high_rank (by omega : 1 ≤ n) ht, mul_sub, sum_sub_distrib, levelSet]
  rw [e₁,e₂]
  rfl

theorem clipping_price (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) {T : Finset (Label n)} (ht : IsKruskal (-c) T) (s : ℝ) :
    (metricData hn hc hx unit ht).D s =
      lpCost (fun e => clipped s (c e)) x - 1 := by
  let f := fun b => clipping (mu:ℝ) (reduced b) (u:ℝ) s
  change (∑ i, charge hc (fun t => ∑ e ∈ levelSet c t, x e) i * f (endpoints hc i)) = _
  rw [charge_transform]
  have h0 : (0:ℝ)*f 0 = 0 := by simp
  have E := transformed_layer hc (show edgeFinset n ⊆ edgeFinset n from Subset.rfl) (fun z => z*f z) h0 x
  unfold levelSet
  rw [E,← unit]
  unfold lpCost
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  have eq : c e * f (c e) = clipped s (c e) - c e := by
    unfold f clipping clipped
    rw [mul_max_of_nonneg _ _ (hc.nonneg e),mul_zero,← max_sub_sub_right]
    simp only [sub_self]
    rw [max_comm]
    congr 1
    ring
  rw [eq,sub_mul]

end Reservations.Grid
